# TFQ-0536 · Failed sameness under a reflexive comparison

Supply a type of presentations and a Boolean comparison `SameK` that returns
true on every diagonal pair. Two presentations are interchangeable under
`SameK` when substituting one for the other preserves every comparison
outcome in both argument positions.

If `SameK p q = false`, then `p` and `q` are non-interchangeable under
`SameK` and `p ≠ q`. Comparing both with `q` distinguishes their profiles
because `SameK q q = true`. If `p = q`, the failed comparison would itself
be a diagonal comparison. The conclusion is relative to the supplied
comparison. Reflexivity is explicit because the constant-false comparison
fails on every pair while preserving every comparison profile.

- [DAG JSON, node TFQ-0536](../../../dag/derivation_dag.json) and [written derivation](../../../dag/derivations/06_wdp/tfq_0536_wdp_failed_sameness.md).
- Lean [`WitnessedDifference.WdpBatch2.failed_sameness_not_interchangeable`](../../../lean4/WitnessedDifference/WdpBatch2.lean) proves the two conclusions. The [receipt](../../../docs/wdp_batch2_verification.json) records an empty axiom list for this theorem.
- Rust [`port_wdp::modules::failed_sameness_not_interchangeable`](../../../code/rust/tests/port/wdp/modules.rs) exercises [`verify_failed_sameness_properties`](../../../code/rust/src/wdp/sameness_and_refinement.rs) on equality, a reflexive asymmetric comparison, and the constant-false control.
- Archived source `WDP-CH01-P01` in the [WDP claim ledger](../../finite_obstruction_calculus/witnessed_difference_programme/witnessed_difference_programme_claim_ledger.md) and [Chapter 1](../../finite_obstruction_calculus/witnessed_difference_programme/witnessed_difference_programme.md#chapter-01).
