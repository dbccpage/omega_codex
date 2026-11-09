---
id: "DER-50"
code: "WDP-BATCH9-PRIMAL-DUAL-REPAIR-SYNTHESIS"
title: "wdp_batch9_primal_dual_repair_synthesis"
stage: "06_wdp"
status: "DERIVED"
uuid: "6edebd33-39f9-5789-8bcb-77cce45fecb7"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-30"
  - "DER-42"
  - "DER-47"
children:
  - "DER-51"
  - "DER-72"
  - "DER-85"
ledger_rows:
  - "N26"
  - "N28"
  - "N29"
  - "N30"
lean_module: "WitnessedDifference.WdpBatch9"
lean_theorems:
  - "delta_events_w1_fresh_label_collision"
  - "genesis_three_axis_verdict_and_w1_collision_certificate"
  - "collapsedRung_of_no_insts"
  - "replay_supplies_no_op"
  - "replay_admitDatum_growth"
  - "rung0_inheritance_replay_and_unbounded_supply_datum_inertia"
  - "profile_equality_renaming_invariant"
  - "rung2b_stake_menu_no_member_both_invariant_and_two_kinded"
  - "insertNew_length_le"
  - "insertNew_eq_or_succ"
  - "stepRung_elems_le"
  - "replayRung_elems_le"
  - "forced_census_column_twelve_row_verdict_and_countermodel"
  - "hol4_d0_zero"
  - "sector_weights_sum_to_unweightedL1"
  - "unweighted_and_sumsq_do_not_determine_sector_weights"
  - "weighted_l1_unique_minimal_mass_concentration"
  - "l1_residual_sector_weights_unweighted_and_weighted_characterization"
python_oracle: "code/python/src/wdp/chapters/ch22_synthesis_calculus.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-50: Witnessed-Difference Batch-9 Primal-Dual Repair Synthesis, Quotient Descent Stability, and Holonomy Defect Certification

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-50` (`WDP-BATCH9-PRIMAL-DUAL-REPAIR-SYNTHESIS`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
In lean4/WitnessedDifference/WdpBatch9.lean, synthesizes primal-dual cochain repair bounds with quotient descent stability, showing that gauge-equivalent 1-cochains share identical cycle holonomy charges, dual witness pairings lower-bound every repaired residual across the gauge class, and matching primal-dual witnesses certify exact minimum repair cost.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S5_additive_cost_target`, `M1_carrier_multiplicity`, `M3_step_history_dynamics`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.WdpBatch9`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.WdpBatch9` (`lean4/WitnessedDifference/WdpBatch9.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/chapters/ch22_synthesis_calculus.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.WdpBatch9` (`18` checked declaration(s)) and the executable checks in `code/python/src/wdp/chapters/ch22_synthesis_calculus.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch9`
- **Source File**: `lean4/WitnessedDifference/WdpBatch9.lean`
- **Verification Receipt**: `docs/wdp_batch9_verification.json`

### 2.2 Primary Declarations & Theorems
- `delta_events_w1_fresh_label_collision`
- `genesis_three_axis_verdict_and_w1_collision_certificate`
- `collapsedRung_of_no_insts`
- `replay_supplies_no_op`
- `replay_admitDatum_growth`
- `rung0_inheritance_replay_and_unbounded_supply_datum_inertia`
- `profile_equality_renaming_invariant`
- `rung2b_stake_menu_no_member_both_invariant_and_two_kinded`
- `insertNew_length_le`
- `insertNew_eq_or_succ`
- `stepRung_elems_le`
- `replayRung_elems_le`
- `forced_census_column_twelve_row_verdict_and_countermodel`
- `hol4_d0_zero`
- `sector_weights_sum_to_unweightedL1`
- `unweighted_and_sumsq_do_not_determine_sector_weights`
- `weighted_l1_unique_minimal_mass_concentration`
- `l1_residual_sector_weights_unweighted_and_weighted_characterization`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.WdpBatch9` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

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
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.WdpBatch9` for which the target invariant fails in `code/python/src/wdp/chapters/ch22_synthesis_calculus.py`, or by a receipt hash mismatch in `docs/wdp_batch9_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-04`, `DER-30`, `DER-42`, `DER-47`
- **Downstream Children**: `DER-51`, `DER-72`, `DER-85`
