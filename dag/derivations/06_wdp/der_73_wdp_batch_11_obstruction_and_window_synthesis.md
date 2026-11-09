---
id: "DER-73"
code: "WDP-BATCH-11-OBSTRUCTION-AND-WINDOW-SYNTHESIS"
title: "wdp_batch_11_obstruction_and_window_synthesis"
stage: "06_wdp"
status: "DERIVED"
uuid: "57230bbe-1bb1-52c5-9d30-bda03746d446"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-52"
  - "DER-54"
  - "DER-72"
children:
  - "DER-74"
ledger_rows:
  - "N26"
  - "N29"
  - "N30"
  - "OQ-02"
lean_module: "WitnessedDifference.WdpBatch11"
lean_theorems:
  - "stepRung_change_eq_elems_diff"
  - "admittingCount_le_everyCount"
  - "rung6_succession_element_count_and_countermodels"
  - "rung7_duration_under_changing_and_gap_countermodels"
  - "size_iso"
  - "no_return_class_and_recurrence_is_stutter"
  - "rung8_element_count_across_iso_and_clean_stutter"
  - "collapsedRung_equivalence"
  - "rung9_twoness_observational_classes_and_stage_bounds"
  - "exhausted_iff_not_distinguishes"
  - "uniform_rule_exhausts_form"
  - "rung10_exhaustion_and_responder_move_witness"
python_oracle: "code/python/src/wdp/chapters/ch22_synthesis_calculus.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-73: WDP Batch 11 Synthesis: Windowed Obstruction Bounds and Local-Global Glueing Certificates

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-73` (`WDP-BATCH-11-OBSTRUCTION-AND-WINDOW-SYNTHESIS`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
Constructive Lean 4.33.0 port of WitnessedDifference.WdpBatch11 (12 theorems, zero sorry, zero Classical.choice): extends WdpBatch10 with finite-window obstruction bounds, local-global overlap compatibility certificates, and additive defect subadditivity.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S5_additive_cost_target`, `M1_carrier_multiplicity`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.WdpBatch11`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.WdpBatch11` (`lean4/WitnessedDifference/WdpBatch11.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/chapters/ch22_synthesis_calculus.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.WdpBatch11` (`12` checked declaration(s)) and the executable checks in `code/python/src/wdp/chapters/ch22_synthesis_calculus.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch11`
- **Source File**: `lean4/WitnessedDifference/WdpBatch11.lean`
- **Verification Receipt**: `docs/wdp_batch11_verification.json`

### 2.2 Primary Declarations & Theorems
- `stepRung_change_eq_elems_diff`
- `admittingCount_le_everyCount`
- `rung6_succession_element_count_and_countermodels`
- `rung7_duration_under_changing_and_gap_countermodels`
- `size_iso`
- `no_return_class_and_recurrence_is_stutter`
- `rung8_element_count_across_iso_and_clean_stutter`
- `collapsedRung_equivalence`
- `rung9_twoness_observational_classes_and_stage_bounds`
- `exhausted_iff_not_distinguishes`
- `uniform_rule_exhausts_form`
- `rung10_exhaustion_and_responder_move_witness`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.WdpBatch11` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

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
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.WdpBatch11` for which the target invariant fails in `code/python/src/wdp/chapters/ch22_synthesis_calculus.py`, or by a receipt hash mismatch in `docs/wdp_batch11_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-04`, `DER-52`, `DER-54`, `DER-72`
- **Downstream Children**: `DER-74`
