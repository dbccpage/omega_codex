# Lean sources

[ReportFibers.lean](ReportFibers.lean) checks report-fiber invariance under finite deterministic update words. Its finite Rust check and source links are in the [derivation record](../dag/derivations/report_fibers_update_words/README.md).

The same module checks bounded-word equivalence and the [stopping rule for finite partition refinement](../dag/derivations/future_equivalence_partition/README.md).

[CertifiedGuardedTransitionPlanner.lean](CertifiedGuardedTransitionPlanner.lean) composes guarded finite transitions, budget accounting, and a goal check into an accepted receipt or a typed refusal that returns the initial state. Its scope and Rust replay are in the [derivation record](../dag/derivations/certified_guarded_transition_planner/README.md).

[Finite.lean](Finite.lean) holds the finite proof and
[Institution.lean](Institution.lean) the institutional declarations, both checked with
the toolchain pinned in [lean-toolchain](lean-toolchain) (`leanprover/lean4:v4.35.0`).
[Divergence.lean](Divergence.lean) holds the
[perception divergence](../documentation/programme/perception_divergence.md) statements.

These files previously lived under `lean/`; that folder was merged here on 2026-11-06
(its `Finite.lean` and `lean-toolchain` were byte-identical to the copies already in
this directory). Receipts and source snapshots under `evidence/` still record the old
`lean/` paths because they describe the tree as it was when they were produced.
