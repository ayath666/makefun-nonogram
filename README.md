# Nonogram solver

A fast, correct nonogram (paint-by-numbers) solver in a single file,
`main.ts`, written for Node 22 with no dependencies. It reads every puzzle
under `/input/<id>/puzzle.txt` and writes `/output/<id>/solution.txt`
(`#` filled, `.` empty, one line per row).

## How it works

- **Exact line solving by dynamic programming.** For each row and column,
  a forward/backward DP over the clue's blocks computes, for every cell,
  whether it can be filled or empty in any completion consistent with the
  cells already known. Cells forced one way in every completion are fixed.
  This is iterated to a fixed point with a work queue (a cell fixed in one
  line wakes the crossing line).
- **Full probing.** Each unknown cell is tried both ways under propagation:
  a value that contradicts forces the other (adopting the surviving trial's
  whole propagated grid), and cells both trials agree on are fixed. Probing
  repeats until a full pass moves nothing.
- **Backtracking.** When probing stalls, the search branches on the most
  constraining unknown cell (the one whose two trials fixed the most cells)
  and recurses. All work is bounded by deterministic per-puzzle budgets, so
  two runs produce byte-identical output — no clock, no randomness, no
  network, no I/O outside `/input` and `/output`.

## Run locally

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Set `MAKEFUN_DEBUG=1` for a per-puzzle solved/work report on stderr.

## License

MIT — see `LICENSE`.
