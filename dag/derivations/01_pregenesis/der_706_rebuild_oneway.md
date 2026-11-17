# DER-706 · The one-way rebuild is the pointing-floor rebuild

## Statement

In lean4/WitnessedDifference/RebuildOneWay.lean (the statement rebuild_o_iff of lean4/Handoffs/InvolutionPrimitive/WirPrimitiveChecks.lean, N8 of the referee answer dag/derivations/01_pregenesis/involution_primitive/WIR_PRIMITIVE_ANSWER_fable.md of 2026-11-11; formal distinctions only, none an operational specification or a performed witnessing). The reading O of DER-705 is the predicate OneWay of DER-331 (o_iff_oneway). Therefore O holds of the least relation on a supplied pair exactly when the endpoints differ (rebuild_o_iff), which is the theorem rebuild_oneway_iff of DER-331. Admissions: S0_lean_core_host, the least-relation rebuild of DER-331, and the reading O of DER-705. Not claimed: a tenth column of the matrix of DER-103; a decision of the four OPEN cells into Bl (OWE-44); any minimum (no comparison class and no cost measure is fixed). This node discharges OWE-3976.

## Axiom dependencies

From the receipt `dag/derivations/01_pregenesis/lean_receipts/wdp_rebuild_oneway_verification.json`, toolchain leanprover/lean4:v4.33.0. `o_iff_oneway` and `rebuild_o_iff` use no axioms. No `propext`, no `Quot.sound`, and no `Classical.choice`.

## Finite check

`least_edge_oneway_on_fin2` in `code/rust/checks/checks_g02/src/rebuild_oneway.rs` checks the four endpoint pairs on `Fin 2`. The least relation is one-way on the two off-diagonal pairs and not on the two diagonal pairs. That sample is not a minimum, and it does not replace the Lean statement on an arbitrary carrier.
