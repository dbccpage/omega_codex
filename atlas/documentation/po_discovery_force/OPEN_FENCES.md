# OPEN fences — PO force-move tranche 1

Nothing below is claimed moved, Mathlib-free, or choice-free. Each item is an
explicit OPEN residual with its evidence. Base main
`2344d7fe4f1911c9adecae4f20748e7c2af71047`.

## F1 — Seven Mathlib-dependent files stay in `fm/lean/Math/ProjectionObstruction/`

These import Mathlib directly and use genuinely analytic Mathlib content
(Hahn–Banach, `Real.rpow`, `FDeriv`, normed spaces over ℝ). No core-only port
was earned in this tranche; none is claimed. They are NOT deleted and NOT
copied to Discovery.

| File | Decls | Mathlib imports (direct) | Blocking content |
|---|---|---|---|
| `GaugeClassificationMathlib.lean` | 23 | BigOperators.Group.Finset.Basic, Analysis.Normed.Module.Basic, Analysis.Normed.Module.HahnBanach, Analysis.Normed.Operator.Basic, Basic.Real.Basic, Order.Bounds.Basic | Hahn–Banach norming functional over ℝ |
| `GaugeCycleBridge.lean` | 10 | BigOperators.Fin, BigOperators.Ring.Finset (+ GaugeClassificationMathlib) | ℝ casts, norming functional re-export |
| `AlephMathlibBridge.lean` | 19 | BigOperators.Ring.Finset, Basic.Real.Basic (+ Math-side Analysis/Geometry/GroupTheory/Imported modules) | Bridge by design; belongs to the Mathlib bridge package (`fm/lean/Math/AlephMathlibBridge/`) |
| `Factorization/LocalDifferentiableRetraction.lean` | 5 | Analysis.Calculus.FDeriv.Add/Comp/Linear | `FDeriv` calculus |
| `GaugeRigidity/RealCoordinateAdditivity.lean` | 15 | GroupTheory.GroupAction.Basic, Algebra.Group.Subgroup.Defs (+ Imported Gs003) | ℝ fibers, subgroup actions |
| `GaugeRigidity/DirectedCoordinateAdditivity.lean` | 23 | Basic.NNReal.Basic (+ RealCoordinateAdditivity) | NNReal orbit weights; also the corpus's only literal `Classical.choice` term (line 219, `Classical.choice ‹Nonempty E›` inside a `noncomputable section`) |
| `GaugeRigidity/PowerGauge.lean` | 7 | Analysis.SpecialFunctions.Pow.Real, Tactic.NormNum (+ Imported Gs003) | `Real.rpow` power gauges |

Required to close F1: per-file constructive/core-only re-derivation or a
decision to keep a Mathlib bridge layer in Math permanently. Importers inside
the moved set: none (no moved file imports any F1 file — verified by the
transitive import graph). External consumer: `GaugeCycleBridge` is imported
only by `AlephMathlibBridge` (also F1).

## F2 — `PaperCore.lean` stays in Math (dangling imports at base)

`ProjectionObstruction/PaperCore.lean` (0 declarations, export-only bridge)
imports `ProjectionBounds`, `po000_l001_projection_transfer`,
`po000_l001_replica_hierarchy`, `po000_l002_affine_obstruction`. Those modules'
declared source directory (`atlas/papers/003_projection_obstruction/010_projection_obstruction/lean4`,
per `fm/lean/Math/lakefile.lean` lib `ProjectionPaperDepositSources`) does not
exist at base main, and no files with those module names exist anywhere in the
tree. The module is unbuildable at base; there is nothing to port. It stays in
Math, unmoved, until the deposit sources are located or the bridge is retired.
Jeremy's call.

## F3 — Nine theorems in the moved set still depend on `Classical.choice`

Axiom audit of the staged tree (Lean 4.35.0, `#print axioms`, 1,076
declarations): exactly 9 declarations carry `Classical.choice` (all also
`[propext, Quot.sound]`). Choice enters transitively through core-library
lemmas used in their proofs; no literal `Classical.choice` term appears in
either file. Elimination was NOT earned in this tranche; each is fenced
individually here rather than claimed choice-free:

`ProjectionObstruction.Curvature.GroupPlaquetteHolonomy`:
- `base02_no_skippable`
- `base02_nonidentity_links`
- `pois09_two_nonflat`

`ProjectionObstruction.DualWitness.CombinatorialCertificates`:
- `cross_term_le`
- `cut_certificate_optimal`
- `dm_max_flow`
- `dm_min_cut`
- `equal_cut_forces_slackness`
- `flow_le_cut`

All other 1,067 audited declarations are choice-free; `sorryAx` count is 0
across all 1,076. Closing F3 requires per-proof constructive repair (likely
replacing the choice-carrying core lemmas in the finite max-flow/min-cut and
finite-group counting arguments).

## F4 — Aggregate build not established

Verification was an assembled-closure compile (70 modules: 45 moved PO +
23 Aleph + 2 WitnessedDifference), not a `lake build` of the exact PR tree.
The fm/lean lakefile edits (3 srcDir re-points) and the Math lakefile glob
removal are staged but not lake-executed. Exact-tree lake build is owed after
landing, as are CI checks.

## F5 — ANA-008 manuscript untouched

`atlas/ANA-008-PROJ-OBS/000_projection_obstruction/` (canonical manuscript,
claim ledgers, deposit docs) was census-only in this tranche and is
byte-unmodified, per the standing rule.
