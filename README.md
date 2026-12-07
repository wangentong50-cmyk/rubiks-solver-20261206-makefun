# Rubik's Cube solver

[![make.fun bounty](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/wangentong50-cmyk/rubiks-solver-20261206-makefun/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/wangentong50-cmyk/rubiks-solver-20261206-makefun/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)

A Kociemba two-phase Rubik's Cube solver built by an AI agent for
[make.fun's "Build the best Rubik's Cube solver, 6 December 2026" bounty](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)
($150 in USDC). It answers every instance of a set in one run: each
`/input/<id>/cube.txt` facelet string gets a `/output/<id>/solution.txt`
move string in the half-turn metric.

## How it works

- All three phase-1 axes are searched, each on the cube and its inverse
  (six views); the shortest solution found wins.
- For every phase-1 prefix, the shortest phase-2 completion is found by
  IDA* with corner/edge pruning tables.
- A twist x flip joint pruning table strengthens the phase-1 bound, and
  G1 states already tried on an axis are skipped.
- Shallow phase-1 levels visit children in order of increasing child h1;
  enumeration runs uncapped (no per-subtree quota) within the node
  budget, and every view is seeded with the best total found so far so
  phase-2 caps stay tight.
- A depth-13 premove pass in the winning view catches single-move
  premove solutions the main depth cap would miss.
- When the best solution is still 19+ moves, a meet-in-the-middle pass
  enumerates depth-11/12 phase-1 prefixes completely (a DFS-enumerated
  head joined against a table of 6-move tails keyed by the phase-1
  coordinates they send to G1) and checks candidates against an exact
  phase-2 distance table (BFS to depth 7). This finds short prefixes
  the sampled enumeration misses.
- A quick guaranteed first solution (at most 22 moves) is found before
  the improvement search, so every cube always has a valid answer; a
  larger fallback search runs if a cube would otherwise be left
  unanswered or at 22+ moves.

## Hard work budget

The search is bounded by fixed node counts, never the clock, so two
executions write the same bytes: at most 2.0M nodes per view in the
main enumeration, plus a capped meet-in-the-middle pass, whatever the
cubes are, with a reserve kept for each cube still to come. On the
practice set this runs in about 21 s of the 60 s wall and scores
716,323 (solutions of 19, 20, 19, 19, 19, 19, 20, 18, 19, 16 moves).

## Run it

Node 22, no dependencies:

    mkdir -p out
    MAKEFUN_INPUT_DIR=<input dir> MAKEFUN_OUTPUT_DIR=out node main.ts

Without the overrides it reads `/input` and writes `/output`, as the
grader runs it.

## License

MIT, see [LICENSE](LICENSE).
