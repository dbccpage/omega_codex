# UROS ascent tower argument loop

Round 1. Four subagents. Each proposal is a separate position. Lean elaborated `UROSAscentTower.lean` once for this round (`lean` exit 0, stdout empty, stderr empty). That elaboration accepts every obligation below, because each named theorem is in the file that elaborated. `lean --run` then printed the same two lines twice. No second round: the passing check is this result. A vote did not end the loop.

## Frame versus lasting

Subagent `01a278da-6b2d-7e11-be4e-66a6e195cfd1`.

`forget` drops a transparent frame and rebuilds a lasting layer with its label. `normalize` is one frame around `forget` and is idempotent. Frame and lasting stay different constructors.

Add: `forget_frame`, `forget_lasting`, `forget_idem`, `normalize_idem`, `obstructions_forget`.

Refuse: the Cosmos draft's single `built` constructor, where every built layer counts toward height and `forget` keeps every built layer.

Lean obligation: `forget_frame`. Result: accept. The theorem is in the file `lean` accepted, and it depends on no axioms.

## Binary orbit

Subagent `01a278da-6b2d-7e11-be4e-66b9b5fa266c`.

At a fixed width, `SameOrbit` is adjacent swaps after `forget`, and it holds exactly when height and the weight of true bits agree. The representative is zeroes then ones. The first bit is not a function of `(height, weight)`.

Add: `orbit_iff`, `fixedWidth_iff`, `toRepresentative`, `weight_range`, `named_collision`, `first_does_not_descend`.

Refuse: `src/omega_engine_v0` signed-graph repair, the 2×2 bowtie, and `square_grid` as this tower. A gauge of edge signs is not the slot orbit.

Lean obligation: `orbit_iff`. Result: accept. The theorem is in the file `lean` accepted. Its proof uses `propext` and `Quot.sound`, which a bare `import Std` elaboration already uses. The file declares no axiom.

## Petal gauge

Subagent `01a278da-6b2d-7e11-be4e-66c8533c99c1`.

A petal is three edge signs read as one cycle parity. Flips at the two non-root vertices cancel. Every bit is a petal with two unsigned tree edges. `exampleBouquet` is `leftOne`.

Add: `gauge_invariant`, `section_replays`.

Refuse: Mathlib, the 420 lambda ids, and registry status words as theorems.

Lean obligation: `gauge_invariant`. Result: accept. The theorem is in the file `lean` accepted, and it depends on no axioms.

## Step repair

Subagent `01a278da-6b2d-7e11-be4e-66d0752a7f5e`.

If the tower is blocked, `step` forgets it and clears every obstruction. If it is clear, `step` lifts one lasting label and height grows by one. A blocked tag does not survive `forget`.

Add: `step_repairs`, `step_ascends`, `obstructions_forget`, `forget_idem`.

Refuse: replacing `step` with the Cosmos draft forget, and adding axioms.

Lean obligation: `step_repairs`. Result: accept. The theorem is in the file `lean` accepted. Its proof uses `propext`.

## Passing check

`lean UROSAscentTower.lean` exit 0. The file contains no `sorry` and no `axiom` declaration.

`lean --run UROSAscentTower.lean` exit 0, twice, identical:

```
Two petals: weight 1, first true
Two slots:  weight 1, first false
```

The shipped file is the original `UROSAscentTower.lean` (SHA-256 `a632c68890a812d00b6517b03e3ab444f29863d07180bd30c11767390c33cc83`). `registry.md` and `registry.json` were not edited. `src/omega_engine_v0` was not edited.
