---
id: "DER-706"
code: "REBUILD-ONE-WAY-AGREES"
lean_module: "WitnessedDifference.RebuildOneWay"
lean_theorems:
  - "o_iff_oneway"
  - "rebuild_o_iff"
rust_oracle: "code/rust/checks/checks_g02/src/rebuild_oneway.rs"
test_tiers:
  unit: "code/rust/checks/checks_g02/tests/test_rebuild_oneway.rs"
  integration: "code/rust/checks/checks_g02/tests/test_rebuild_oneway.rs"
  e2e: "code/rust/checks/checks_g02/tests/test_rebuild_oneway.rs"
  mutation: "code/rust/checks/checks_g02/tests/test_rebuild_oneway.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-706 · The one-way rebuild is the pointing-floor rebuild

## §1. Mathematical Statement

In fm/lean/ProofChecks/WitnessedDifference/RebuildOneWay.lean (the statement rebuild_o_iff of lean4/Handoffs/InvolutionPrimitive/WirPrimitiveChecks.lean, N8 of the referee answer dag/derivations/01_pregenesis/involution_primitive/WIR_PRIMITIVE_ANSWER_fable.md of 2026-11-11; formal distinctions only, none an operational specification or a performed witnessing). The reading O of DER-705 is the predicate OneWay of DER-331 (o_iff_oneway). Therefore O holds of the least relation on a supplied pair exactly when the endpoints differ (rebuild_o_iff), which is the theorem rebuild_oneway_iff of DER-331. Admissions: S0_lean_core_host, the least-relation rebuild of DER-331, and the reading O of DER-705. This node discharges OWE-3976.

## §2. Formal Proof Correspondence

From the receipt `dag/derivations/01_pregenesis/evidence/lean_receipts/wdp_rebuild_oneway_verification.json`, toolchain leanprover/lean4:v4.33.0. `o_iff_oneway` and `rebuild_o_iff` use no axioms. No `propext`, no `Quot.sound`, and no `Classical.choice`.

## §3. Computational Complexity / Mechanics

`least_edge_oneway_on_fin2` in `code/rust/checks/checks_g02/src/rebuild_oneway.rs` checks the four endpoint pairs on `Fin 2`. The least relation is one-way on the two off-diagonal pairs and not on the two diagonal pairs. The test `least_edge_on_fin2_is_oneway_exactly_off_the_diagonal` asserts that sample. The same file is cited for every test tier. There is no separate mutation suite. That sample is not a minimum, and it does not replace the Lean statement on an arbitrary carrier.

## §4. Falsification Criteria / Negative Controls

Not claimed: a tenth column of the matrix of DER-103; a decision of the four OPEN cells into Bl (OWE-44); any minimum (no comparison class and no cost measure is fixed). A diagonal pair reported as one-way, or an off-diagonal pair reported as not one-way, would fail the finite check. That sample is not a minimum.
