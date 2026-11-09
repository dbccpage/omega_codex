---
id: "DER-75"
code: "WDP-BATCH-13-TERMINAL-CAPSTONE-SYNTHESIS"
title: "wdp_batch_13_terminal_capstone_synthesis"
stage: "06_wdp"
status: "DERIVED"
uuid: "130bbf07-82ff-5b9d-a273-f332fcad5e48"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-62"
  - "DER-64"
  - "DER-74"
children:
  - "IMG-04"
  - "IMG-09"
  - "IMG-10"
ledger_rows:
  - "N00"
  - "N20"
  - "N29"
  - "N33"
  - "OQ-08"
lean_module: "WitnessedDifference.WdpBatch13"
lean_theorems:
  - "guardedEnforcement_respects_boundary"
  - "o05_authorization_firewall_and_policy_enforcement_separation"
  - "int_natAbs_add_le"
  - "m1_int_paired_bound"
  - "wdp_meron_m1_scoped_finite_correlation_and_scaling_obstruction"
  - "binary_spin_fourth_cumulant_neg_two"
  - "wdp_meron_m2_scoped_fourth_cumulant_nonselection"
  - "m3_margin_positivity_bypass"
  - "wdp_meron_m3_gate_e_obstruction_and_margin_bypass"
  - "mul4_rev"
  - "finite_history_sum_eq_ordered_trace"
  - "signed_vs_unsigned_trace_discrepancy"
  - "wdp_meron_spacetime_finite_history_trace_and_sign_discrepancy"
python_oracle: "code/python/src/wdp/chapters/ch22_synthesis_calculus.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-75: WDP Batch 13 Terminal Synthesis: End-to-End Witnessed Difference Programme Replay Closure

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-75` (`WDP-BATCH-13-TERMINAL-CAPSTONE-SYNTHESIS`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
Constructive Lean 4.33.0 port of WitnessedDifference.WdpBatch13 (13 theorems, zero sorry, zero Classical.choice): completes the Batch 9-13 synthesis chain across distinction floor, retention choice, tree gauge normalization, simplicial cohomology, and Gaussian-integer quantum readout invariants.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S4_retention_state_bit`, `S5_additive_cost_target`, `M1_carrier_multiplicity`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.WdpBatch13`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.WdpBatch13` (`lean4/WitnessedDifference/WdpBatch13.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/chapters/ch22_synthesis_calculus.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.WdpBatch13` (`13` checked declaration(s)) and the executable checks in `code/python/src/wdp/chapters/ch22_synthesis_calculus.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch13`
- **Source File**: `lean4/WitnessedDifference/WdpBatch13.lean`
- **Verification Receipt**: `docs/wdp_batch13_verification.json`

### 2.2 Primary Declarations & Theorems
- `guardedEnforcement_respects_boundary`
- `o05_authorization_firewall_and_policy_enforcement_separation`
- `int_natAbs_add_le`
- `m1_int_paired_bound`
- `wdp_meron_m1_scoped_finite_correlation_and_scaling_obstruction`
- `binary_spin_fourth_cumulant_neg_two`
- `wdp_meron_m2_scoped_fourth_cumulant_nonselection`
- `m3_margin_positivity_bypass`
- `wdp_meron_m3_gate_e_obstruction_and_margin_bypass`
- `mul4_rev`
- `finite_history_sum_eq_ordered_trace`
- `signed_vs_unsigned_trace_discrepancy`
- `wdp_meron_spacetime_finite_history_trace_and_sign_discrepancy`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.WdpBatch13` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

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
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.WdpBatch13` for which the target invariant fails in `code/python/src/wdp/chapters/ch22_synthesis_calculus.py`, or by a receipt hash mismatch in `docs/wdp_batch13_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-04`, `DER-62`, `DER-64`, `DER-74`
- **Downstream Children**: `IMG-04`, `IMG-09`, `IMG-10`
