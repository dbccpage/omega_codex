---
id: "DER-33"
code: "OMEGA-ADMISSION-REPLAY-WDP-BRIDGE"
title: "omega_admission_replay_wdp_bridge"
stage: "06_wdp"
status: "DERIVED"
uuid: "271fc1fe-81b0-5919-b9bf-65261776aa09"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-06"
  - "DER-08"
  - "DER-24"
  - "DER-31"
  - "DER-32"
children:
  - "DER-37"
  - "DER-57"
  - "DER-70"
ledger_rows:
  - "N16"
  - "N18"
  - "OQ-05"
  - "RT-09"
lean_module: "AdmissionReplay"
lean_theorems:
  - "replay_eq_applyDelta"
  - "accepted_iff_history"
  - "history_endpoint"
  - "refusal_iff_no_history"
  - "composed_events"
  - "composed_cost"
  - "endpoint_question"
  - "history_keeps_separation"
  - "move_step_commutes"
  - "presented_moves_replay"
  - "literal_prefix_replay"
  - "rooted_accepted_history"
  - "rooted_refusal"
  - "supply_empty"
  - "datum_changes_empty"
  - "data_prefix_replay"
  - "reading_initializations"
  - "unary_endpoints"
  - "unary_separations"
  - "unary_prices"
  - "invalid_order_refuses"
  - "malformed_refuses"
  - "same_endpoint_different_occurrences"
  - "accepted_idle_not_refusal"
  - "fresh_response_has_history"
  - "multi_ledger_scaled_budget_arithmetic"
  - "step_multi_ledger_wdp_world_admit_commutes_of_funded"
  - "step_multi_ledger_wdp_world_require_commutes_of_funded"
  - "step_multi_ledger_wdp_world_non_aux_events_commute"
  - "multi_ledger_resolves_interleaved_embezzlement_trace"
  - "multi_ledger_prevents_intra_auxiliary_cross_subsidization"
  - "multi_ledger_residual_boundaries_cEv_zero_and_underfunded"
  - "multi_locus_co_membership_collapses_pair"
  - "sepB_multi_locus_false_of_all_singletons_false"
  - "sepB_multi_locus_implies_exists_singleton_sepB"
  - "increaseB_false_of_constituent_singletons_present"
  - "multi_locus_mark_refinement_protocol_and_obstruction"
  - "proj_replenish_aux_pools_invariant"
  - "step_replenished_multi_ledger_commutes_all_events"
  - "replay_replenished_multi_ledger_commutes"
  - "unreplenished_aux_pools_monotone_and_exhaustion_boundary"
python_oracle: "code/python/src/wdp/chapters/ch22_synthesis_calculus.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-33: Omega Regime4-to-WitnessedDifference Admission Replay Adapter, Occurrence Pricing, and 365-Case Bounded Corpus

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-33` (`OMEGA-ADMISSION-REPLAY-WDP-BRIDGE`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
In lean4/AdmissionReplay.lean, bridges OmegaCodex.MinimalSeparation (Regime4, Item4, applyItem4, applyDelta4, collapsed4Bool) with WitnessedDifference.GenerativeHistoryCompression and WitnessedDifference.GenesisConstruction: establishes exact equivalence between TransitionSystem.replay and applyDelta4 (replay_eq_applyDelta, accepted_iff_history, history_endpoint, refusal_iff_no_history), additive occurrence pricing and separation retention across composed histories (composed_events, composed_cost, endpoint_question, history_keeps_separation), literal genesis move compilation and supply-vs-admission distinction (move_step_commutes, presented_moves_replay, literal_prefix_replay, rooted_accepted_history, rooted_refusal, supply_empty, datum_changes_empty, data_prefix_replay, reading_initializations), concrete unary separation, order/well-formedness refusal, and fresh-response continuation witnesses (unary_endpoints, unary_separations, unary_prices, invalid_order_refuses, malformed_refuses, same_endpoint_different_occurrences, accepted_idle_not_refusal, fresh_response_has_history), 4-Pool Multi-Ledger world transition semantics (step_multi_ledger_wdp_world, replay_multi_ledger_wdp_world) under positive event cost (multi_ledger_scaled_budget_arithmetic, step_multi_ledger_wdp_world_admit_commutes_of_funded, step_multi_ledger_wdp_world_require_commutes_of_funded, step_multi_ledger_wdp_world_non_aux_events_commute, multi_ledger_resolves_interleaved_embezzlement_trace, multi_ledger_prevents_intra_auxiliary_cross_subsidization, multi_ledger_residual_boundaries_cEv_zero_and_underfunded), and multi-locus view refinement and auxiliary pool replenishment protocols (multi_locus_co_membership_collapses_pair, sepB_multi_locus_false_of_all_singletons_false, sepB_multi_locus_implies_exists_singleton_sepB, increaseB_false_of_constituent_singletons_present, multi_locus_mark_refinement_protocol_and_obstruction, proj_replenish_aux_pools_invariant, step_replenished_multi_ledger_commutes_all_events, replay_replenished_multi_ledger_commutes, unreplenished_aux_pools_monotone_and_exhaustion_boundary), paired with 365 bounded corpus cases and 6 Lean kernel negative mutation controls in scripts/check_admission_replay.py.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S5_additive_cost_target`, `M1_carrier_multiplicity`, `M2_indexed_context_family`, `M3_step_history_dynamics`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `AdmissionReplay`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `AdmissionReplay` (`lean4/AdmissionReplay.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/chapters/ch22_synthesis_calculus.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `AdmissionReplay` (`41` checked declaration(s)) and the executable checks in `code/python/src/wdp/chapters/ch22_synthesis_calculus.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `AdmissionReplay`
- **Source File**: `lean4/AdmissionReplay.lean`
- **Verification Receipt**: `docs/admission_replay_verification.json`

### 2.2 Primary Declarations & Theorems
- `replay_eq_applyDelta`
- `accepted_iff_history`
- `history_endpoint`
- `refusal_iff_no_history`
- `composed_events`
- `composed_cost`
- `endpoint_question`
- `history_keeps_separation`
- `move_step_commutes`
- `presented_moves_replay`
- `literal_prefix_replay`
- `rooted_accepted_history`
- `rooted_refusal`
- `supply_empty`
- `datum_changes_empty`
- `data_prefix_replay`
- `reading_initializations`
- `unary_endpoints`
- `unary_separations`
- `unary_prices`
- `invalid_order_refuses`
- `malformed_refuses`
- `same_endpoint_different_occurrences`
- `accepted_idle_not_refusal`
- `fresh_response_has_history`
- `multi_ledger_scaled_budget_arithmetic`
- `step_multi_ledger_wdp_world_admit_commutes_of_funded`
- `step_multi_ledger_wdp_world_require_commutes_of_funded`
- `step_multi_ledger_wdp_world_non_aux_events_commute`
- `multi_ledger_resolves_interleaved_embezzlement_trace`
- `multi_ledger_prevents_intra_auxiliary_cross_subsidization`
- `multi_ledger_residual_boundaries_cEv_zero_and_underfunded`
- `multi_locus_co_membership_collapses_pair`
- `sepB_multi_locus_false_of_all_singletons_false`
- `sepB_multi_locus_implies_exists_singleton_sepB`
- `increaseB_false_of_constituent_singletons_present`
- `multi_locus_mark_refinement_protocol_and_obstruction`
- `proj_replenish_aux_pools_invariant`
- `step_replenished_multi_ledger_commutes_all_events`
- `replay_replenished_multi_ledger_commutes`
- `unreplenished_aux_pools_monotone_and_exhaustion_boundary`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `AdmissionReplay` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/chapters/ch22_synthesis_calculus.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `AdmissionReplay` for which the target invariant fails in `code/python/src/wdp/chapters/ch22_synthesis_calculus.py`, or by a receipt hash mismatch in `docs/admission_replay_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-04`, `DER-06`, `DER-08`, `DER-24`, `DER-31`, `DER-32`
- **Downstream Children**: `DER-37`, `DER-57`, `DER-70`
