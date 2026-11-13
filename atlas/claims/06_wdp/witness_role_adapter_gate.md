# DER-341 · Adapter gate for the seven Rust witness tags

The tags are Registration, Distinction, Residual, Observation, Evaluation,
Reaccess, and Receipt. A request with the same source and target tag passes
the gate without a declaration. A request to change tags passes exactly
when the declaration list contains the adapter for that ordered pair.
Otherwise the gate returns `ScopeViolation`.

Lean represents each declaration by an ordered pair of tags. Rust represents
it by the exact name `ADAPTER_<SOURCE>_TO_<TARGET>`. Passing the gate
establishes declaration membership. The validity of the declared hypothesis
and the construction of the resulting token are separate obligations.

- [DAG JSON, node DER-341](../../../dag/derivation_dag.json) and [written derivation](../../../dag/derivations/06_wdp/der_341_witness_role_adapter_gate.md).
- Lean [`WitnessRoleAdapter`](../../../lean4/WitnessedDifference/WitnessRoleAdapter.lean) establishes `same_role_passes_gate`, `cross_role_passes_gate_iff_declared`, and `undeclared_cross_role_refuses`. The [receipt](../../../lean4/WitnessedDifference/WitnessRoleAdapter.verification.json) records `propext` for each theorem.
- Rust [`adapt_witness_role`](../../../code/rust/src/wdp/chapters/ch02_residuals_witness.rs) is checked by [`port_wdp::chapters::ch02_adapter_gate_all_ordered_pairs`](../../../code/rust/tests/port/wdp/chapters.rs) on all 49 ordered pairs. The test checks seven same-tag requests and tests each of the 42 tag changes with missing, reversed, and exact declarations.
- Archived source `WDP-CH02-P01` in the [WDP claim ledger](../../finite_obstruction_calculus/witnessed_difference_programme/witnessed_difference_programme_claim_ledger.md) and [Chapter 2](../../finite_obstruction_calculus/witnessed_difference_programme/witnessed_difference_programme.md#chapter-02). This reconstruction uses the seven Rust tags as its carrier. The manuscript gives its own witness taxonomy.
