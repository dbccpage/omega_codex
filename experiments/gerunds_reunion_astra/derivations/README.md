# Astra derivations and verification records

The eleven packet triplets retain their request, response, and public output. The [run manifest](run_manifest.json) records their IDs, order, and digests. The paper's [packet audit](../paper.md#2-source-lineage-and-astra-packet-audit) gives the claims and review boundaries.

Packet outputs are available for [G01](g01_output.md), [G02](g02_output.md), [G03](g03_output.md), [G04](g04_output.md), [G05](g05_output.md), [G06](g06_output.md), [G07](g07_output.md), [G03 addendum](g03_addendum_output.md), [G06 follow-up](g06_followup_output.md), [G07 pinned Neon](g07_pinned_neon_output.md), and [G09 Bell integration](g09_bell_marginal_integration_output.md).

- [N2–N4 bundle](n2_n4_evidence_bundle.md) records pre-PR exports and their newline-hash caveats.
- [Finite receipt](finite_verification_receipt.json), [G04–G07/Neon receipt](g04_g07_and_neon_receipt.json), and [independent verification receipt](independent_verification_receipt.json) are historical check outputs. The [paper's verification record](../paper.md#10-verification-record-checker-defects-and-repository-pins) identifies the tests their defects disqualify.
- The [T01/T03/T06 Lean receipt](t01_t03_t06_lean_gate_receipt.json) binds the six historical source hashes and records the T03 failure.
- The [relocation replay receipt](t01_t03_t06_relocation_receipt.json) records the same six source variants at the consolidated paths against commit `3133ab2abc94473f341c7bdaed04e60379fb6135`.

The [follow-up manifest](next_ten_targets_manifest.json) binds all ten request, response and output triplets stored here. The [current register](../next_ten_targets/next_ten_consolidated.md) links the results to the [case M schedule](encounter_schedule.md), [action policy](encounter_payoff.md), [independent challenge](encounter_falsification.md) and [Lean replay](encounter_lean_receipt.json).

[The Living Decision](living_decision_derivation.md) develops the source-cue schedule and conditional action rule. The [full derivation](../living_decisions/living_decision_derivation.md) gives the worked encounter. The [six-prompt audit](../docs/living_decision_reasoning_and_timing_audit.md) refers to the [preserved source](../docs/living_decision_derivation_audited_source.md). The [audit replay](living_decision_audit_receipt.json) covers the 36 existing Lean declarations, both compiled T06 tables, and 18 Rust tests. The [review replay](living_decision_review_receipt.json) and [first replay](living_decision_receipt.json) retain their earlier scopes.
