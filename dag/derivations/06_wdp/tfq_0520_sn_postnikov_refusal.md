---
id: "TFQ-0520"
code: "PGW-SN-POSTNIKOV-REFUSAL"
title: "sn-postnikov-refusal"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "e3ff16d7-f5d8-5b58-983b-34d9b2631e2b"
parents:
  - "TFQ-0516"
children:
  - "TFQ-0381"
ledger_rows:
  - "MSSN-CH08-P01"
lean_module: "WitnessedDifference.WdpBatch8"
lean_theorems:
  - "WitnessedDifference.WdpBatch8.snPi0"
  - "WitnessedDifference.WdpBatch8.postnikov_preserves_pi0_refutes_sn_tower"
  - "WitnessedDifference.WdpBatch8.sn_stage_and_postnikov_depth_independent"
---

<!-- markdownlint-configure-file { "MD013": false, "MD025": {"front_matter_title": ""} } -->

# TFQ-0520: Finite S(n) counts across stages

- **Statement** The declared S(n) count is zero at stage 0 and one at stage 1. No natural number agrees with this count at every stage. At a fixed stage a supplied count agrees at all depths under the function that ignores the depth argument.
- **Holds On (Terms)** The two checked statements use `S0_lean_core_host` and the declared functions `snPi0` and `postnikovPi0`. Applying the result to a topological tower requires a realization and evidence linking its component counts to `snPi0`.
- **Discharges / Extends** The two values refute a fixed-count assignment for this model. If a realization of these stages has those component counts and is compared with a fixed-space tower preserving them, the differing counts obstruct that comparison.
- **Counterexamples / Excluded Scope** The checked count argument applies to the declared function. A topological realization and the correspondence between its maps and the documented stages remain open.
- **Lean / Rust / Receipt Pointers** The named Nat theorems in WdpBatch8 have empty axiom lists in the retained receipt. [Lean statements](../../../lean4/WitnessedDifference/WdpBatch8.lean#L31-L60) · [Recorded axiom receipt](evidence/lean_receipts/wdp_batch8_verification.json)

countermodel: The declared stages 0 and 1 have counts 0 and 1. A separate constant assignment can send both stages to 1.

obstructs: The first pair defeats a constant assignment to the declared counts. The second model defeats inferring differing component counts from the stage labels alone.

The first theorem spells out the two defining values, their inequality, and
the impossibility of extending either one to a fixed count at every stage.
The second theorem is reflexivity after unfolding the function of stage and
depth. The next evidence needed for the topological comparison is the
realization, its maps and the term connecting its component counts to the
declared finite function. [Source comparison](../integration/tfqm/stage_05_records.md) ·
[Ledger disposition WDP-P001-017](../../../atlas/archive/000_genesis/paper/paper_claim_ledger.md#wdp-p001-017)

The native DAG places this result in stage 06. The imported TFQM stage record
preserves its own source statement and neighboring records. [Native DAG node](../../v2/nodes/fd/tfq-0520.json) ·
[Stage 05 source dossier](../05_mssn_sn/tfq_0520_sn_postnikov_refusal.md)
