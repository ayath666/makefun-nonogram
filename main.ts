// Nonogram solver — original implementation.
//
// Strategy: exact line solving by dynamic programming (for every row/column,
// compute which cells can be filled / empty in any completion consistent with
// the cells already known), iterated to a fixed point; full probing (try each
// unknown cell both ways under propagation — a value that contradicts forces
// the other, the surviving trial's whole propagated grid is adopted, and
// cells both trials agree on are fixed); and depth-first backtracking on a
// single cell when probing stalls. All work is bounded by deterministic work
// budgets, so two runs always produce identical output. No clock, no
// randomness, no I/O outside /input and /output (plus MAKEFUN_* overrides
// for local runs).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Deterministic per-puzzle work budgets (one unit = one propagate call).
// Sized so even a worst case (every puzzle exhausting its budget) stays well
// inside the 60 s wall on one CPU.
function workBudget(cells) {
  if (cells <= 900) return 60000;
  if (cells <= 2600) return 25000;
  return 18000;
}

function parsePuzzle(text) {
  const lines = text.split('\n');
  const [w, h] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (s) => (s.trim() === '0' ? [] : s.trim().split(/\s+/).map(Number));
  const rows = [];
  const cols = [];
  for (let i = 0; i < h; i++) rows.push(clue(lines[1 + i] ?? '0'));
  for (let j = 0; j < w; j++) cols.push(clue(lines[1 + h + j] ?? '0'));
  return { w, h, rows, cols };
}

// Reusable scratch buffers (single-threaded use; contents valid only until
// the next call that writes the same buffer).
function makeScratch(maxN, maxK) {
  const W = maxK + 1;
  return {
    W,
    pref: new Uint8Array((maxN + 1) * W),
    suff: new Uint8Array((maxN + 1) * W),
    fill: new Uint8Array(maxN),
    emp: new Uint8Array(maxN),
    cnt: new Float64Array((maxN + 1) * W),
    line: new Int8Array(maxN),
    tmp: new Int8Array(maxN),
  };
}

// ---- line DP -------------------------------------------------------------
// state: Int8Array of length n with UNKNOWN/FILLED/EMPTY.
// Returns null when no completion exists, else { fill, emp } (sc.fill /
// sc.emp, first n entries).
function linePoss(state, clue, sc) {
  const n = state.length;
  const k = clue.length;
  const W = sc.W;
  const pref = sc.pref;
  const suff = sc.suff;
  pref.fill(0, 0, (n + 1) * W);
  suff.fill(0, 0, (n + 1) * W);
  pref[0] = 1;
  for (let i = 1; i <= n; i++) {
    for (let j = 0; j <= k; j++) {
      let v = 0;
      if (state[i - 1] !== FILLED && pref[(i - 1) * W + j]) v = 1;
      if (j > 0) {
        const b = clue[j - 1];
        if (i >= b) {
          let ok = true;
          for (let t = i - b; t < i; t++) if (state[t] === EMPTY) { ok = false; break; }
          if (ok) {
            if (i - b === 0) { if (j - 1 === 0) v = 1; }
            else if (state[i - b - 1] !== FILLED && pref[(i - b - 1) * W + (j - 1)]) v = 1;
          }
        }
      }
      pref[i * W + j] = v;
    }
  }
  if (!pref[n * W + k]) return null;
  suff[n * W + k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    for (let j = 0; j <= k; j++) {
      let v = 0;
      if (state[i] !== FILLED && suff[(i + 1) * W + j]) v = 1;
      if (j < k) {
        const b = clue[j];
        if (i + b <= n) {
          let ok = true;
          for (let t = i; t < i + b; t++) if (state[t] === EMPTY) { ok = false; break; }
          if (ok) {
            if (i + b === n) { if (j + 1 === k) v = 1; }
            else if (state[i + b] !== FILLED && suff[(i + b + 1) * W + (j + 1)]) v = 1;
          }
        }
      }
      suff[i * W + j] = v;
    }
  }
  const fill = sc.fill;
  const emp = sc.emp;
  for (let p = 0; p < n; p++) {
    emp[p] = 0;
    fill[p] = 0;
    if (state[p] !== FILLED) {
      for (let j = 0; j <= k; j++) {
        if (pref[p * W + j] && suff[(p + 1) * W + j]) { emp[p] = 1; break; }
      }
    }
    if (state[p] === EMPTY) continue;
    let ok = false;
    for (let j = 0; j < k && !ok; j++) {
      const b = clue[j];
      for (let s = p - b + 1; s <= p; s++) {
        if (s < 0 || s + b > n) continue;
        if (s > 0) { if (state[s - 1] === FILLED || !pref[(s - 1) * W + j]) continue; }
        else if (j !== 0) continue;
        let good = true;
        for (let t = s; t < s + b; t++) if (state[t] === EMPTY) { good = false; break; }
        if (!good) continue;
        const e = s + b - 1;
        if (e + 1 === n) { if (j + 1 === k) { ok = true; break; } }
        else if (state[e + 1] !== FILLED && suff[(e + 2) * W + (j + 1)]) { ok = true; break; }
      }
    }
    fill[p] = ok ? 1 : 0;
  }
  return { fill, emp };
}

// ---- propagation ---------------------------------------------------------
// grid: Int8Array(w*h). Applies line solving to a fixpoint starting from
// `seeds` (line ids; null = all lines). Returns the number of cells fixed,
// or -1 on contradiction. Counts one work unit per call in ctx.
function propagate(grid, w, h, rows, cols, sc, ctx, seeds) {
  ctx.work++;
  if (ctx.work > ctx.budget) throw new BudgetOut();
  const total = h + w;
  const queue = [];
  const inQ = new Uint8Array(total);
  if (seeds === null) {
    for (let i = 0; i < total; i++) { queue.push(i); inQ[i] = 1; }
  } else {
    for (const id of seeds) if (!inQ[id]) { queue.push(id); inQ[id] = 1; }
  }
  const line = sc.line;
  let qh = 0;
  let fixed = 0;
  while (qh < queue.length) {
    const id = queue[qh++];
    inQ[id] = 0;
    const isRow = id < h;
    const idx = isRow ? id : id - h;
    const clue = isRow ? rows[idx] : cols[idx];
    const n = isRow ? w : h;
    for (let p = 0; p < n; p++) {
      line[p] = grid[isRow ? idx * w + p : p * w + idx];
    }
    const poss = linePoss(line.subarray(0, n), clue, sc);
    if (poss === null) return -1;
    for (let p = 0; p < n; p++) {
      const cell = isRow ? idx * w + p : p * w + idx;
      const cur = grid[cell];
      const canF = poss.fill[p] === 1;
      const canE = poss.emp[p] === 1;
      if (!canF && !canE) return -1;
      if (cur === FILLED && !canF) return -1;
      if (cur === EMPTY && !canE) return -1;
      if (cur !== UNKNOWN) continue;
      let nv = UNKNOWN;
      if (canF && !canE) nv = FILLED;
      else if (canE && !canF) nv = EMPTY;
      if (nv === UNKNOWN) continue;
      grid[cell] = nv;
      fixed++;
      const cross = isRow ? h + p : p;
      if (!inQ[cross]) { queue.push(cross); inQ[cross] = 1; }
    }
  }
  return fixed;
}

function countUnknown(grid) {
  let u = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) u++;
  return u;
}

// ---- probing -------------------------------------------------------------
// One full probing round over the unknown cells, in row-major order.
// For each cell, try FILLED then EMPTY under propagation seeded by the
// cell's row and column:
//   - one value contradicts: the other is forced, and the surviving trial's
//     whole propagated grid is adopted;
//   - both contradict: the puzzle is contradictory under this grid;
//   - neither contradicts: every cell both trials agree on is fixed.
// Returns { contradiction, solved, fixed, branchCell, branchVal }.
// `unknown` is the grid's unknown count on entry; the round keeps it exact.
function probeRound(grid, w, h, rows, cols, sc, ctx, unknown) {
  let fixed = 0;
  let branchCell = -1;
  let branchScore = -1;
  let branchVal = FILLED;
  const seeds = [0, 0];
  for (let cell = 0; cell < grid.length; cell++) {
    if (grid[cell] !== UNKNOWN) continue;
    const r = Math.floor(cell / w);
    const c = cell - r * w;
    seeds[0] = r;
    seeds[1] = h + c;
    const before = unknown;
    const t1 = grid.slice();
    t1[cell] = FILLED;
    const f1 = propagate(t1, w, h, rows, cols, sc, ctx, seeds);
    if (f1 >= 0 && before - 1 - f1 === 0) {
      grid.set(t1);
      return { contradiction: false, solved: true, fixed: fixed + 1 + f1, branchCell: -1, branchVal: FILLED };
    }
    const t2 = grid.slice();
    t2[cell] = EMPTY;
    const f2 = propagate(t2, w, h, rows, cols, sc, ctx, seeds);
    if (f2 >= 0 && before - 1 - f2 === 0) {
      grid.set(t2);
      return { contradiction: false, solved: true, fixed: fixed + 1 + f2, branchCell: -1, branchVal: FILLED };
    }
    if (f1 < 0 && f2 < 0) return { contradiction: true, solved: false, fixed, branchCell: -1, branchVal: FILLED };
    if (f1 < 0) {
      // FILLED contradicts: adopt the EMPTY trial wholesale.
      grid.set(t2);
      unknown = before - 1 - f2;
      fixed += 1 + f2;
      continue;
    }
    if (f2 < 0) {
      grid.set(t1);
      unknown = before - 1 - f1;
      fixed += 1 + f1;
      continue;
    }
    // Neither contradicts: fix the cells both trials agree on.
    let agreed = 0;
    const changedLines = [];
    const seenLine = new Uint8Array(h + w);
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] === UNKNOWN && t1[i] !== UNKNOWN && t1[i] === t2[i]) {
        grid[i] = t1[i];
        agreed++;
        const rr = Math.floor(i / w);
        const cc = i - rr * w;
        if (!seenLine[rr]) { seenLine[rr] = 1; changedLines.push(rr); }
        if (!seenLine[h + cc]) { seenLine[h + cc] = 1; changedLines.push(h + cc); }
      }
    }
    if (agreed > 0) {
      fixed += agreed;
      unknown -= agreed;
      const f = propagate(grid, w, h, rows, cols, sc, ctx, changedLines);
      if (f < 0) return { contradiction: true, solved: false, fixed, branchCell: -1, branchVal: FILLED };
      unknown -= f;
      fixed += f;
      if (unknown === 0) return { contradiction: false, solved: true, fixed, branchCell: -1, branchVal: FILLED };
    }
    const score = f1 < f2 ? f1 : f2;
    if (score > branchScore) {
      branchScore = score;
      branchCell = cell;
      branchVal = f1 >= f2 ? FILLED : EMPTY;
    }
  }
  return { contradiction: false, solved: unknown === 0, fixed, branchCell, branchVal };
}

// ---- search --------------------------------------------------------------
class BudgetOut extends Error {}

function search(grid, w, h, rows, cols, sc, ctx) {
  // Propagate + probe to a fixpoint; branch only when probing stalls.
  let unknown = countUnknown(grid);
  for (;;) {
    const f = propagate(grid, w, h, rows, cols, sc, ctx, null);
    if (f < 0) return null;
    unknown -= f;
    if (unknown === 0) return grid;
    const pr = probeRound(grid, w, h, rows, cols, sc, ctx, unknown);
    if (pr.contradiction) return null;
    if (pr.solved) return grid;
    unknown -= pr.fixed;
    if (pr.fixed > 0) continue; // probing fixed cells; loop to re-propagate
    // Probing stalled: branch on the most constraining unknown cell.
    let cell = pr.branchCell;
    let first = pr.branchVal;
    if (cell < 0) {
      for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) { cell = i; break; }
      if (cell < 0) return grid;
      first = FILLED;
    }
    const second = first === FILLED ? EMPTY : FILLED;
    for (const v of [first, second]) {
      const next = grid.slice();
      next[cell] = v;
      const res = search(next, w, h, rows, cols, sc, ctx);
      if (res !== null) return res;
    }
    return null;
  }
}

function solvePuzzle(puzzle) {
  const { w, h, rows, cols } = puzzle;
  const maxK = Math.max(1, ...rows.map((r) => r.length), ...cols.map((r) => r.length));
  const sc = makeScratch(Math.max(w, h), maxK);
  const grid = new Int8Array(w * h); // all UNKNOWN
  const ctx = { work: 0, budget: workBudget(w * h) };
  try {
    const solved = search(grid, w, h, rows, cols, sc, ctx);
    if (solved !== null) {
      if (process.env.MAKEFUN_DEBUG) console.error(`solved ${w}x${h} work=${ctx.work}`);
      return { grid: solved, solved: true, work: ctx.work };
    }
  } catch (e) {
    if (!(e instanceof BudgetOut)) throw e;
  }
  if (process.env.MAKEFUN_DEBUG) {
    console.error(`UNSOLVED ${w}x${h} work=${ctx.work} budget=${ctx.budget} unknown=${countUnknown(grid)}/${w * h}`);
  }
  // Budget exhausted or no solution found in the explored space: return the
  // partial grid with unknowns emptied — always a valid-format answer.
  const partial = grid.slice();
  for (let i = 0; i < partial.length; i++) if (partial[i] === UNKNOWN) partial[i] = EMPTY;
  return { grid: partial, solved: false, work: ctx.work };
}

function gridText(grid, w, h) {
  const out = [];
  for (let r = 0; r < h; r++) {
    let s = '';
    for (let c = 0; c < w; c++) s += grid[r * w + c] === FILLED ? '#' : '.';
    out.push(s);
  }
  return out.join('\n') + '\n';
}

function main() {
  const ids = readdirSync(INPUT).sort();
  for (const id of ids) {
    const puzzle = parsePuzzle(readFileSync(join(INPUT, id, 'puzzle.txt'), 'utf8'));
    const { grid } = solvePuzzle(puzzle);
    mkdirSync(join(OUTPUT, id), { recursive: true });
    writeFileSync(join(OUTPUT, id, 'solution.txt'), gridText(grid, puzzle.w, puzzle.h));
  }
}

main();
