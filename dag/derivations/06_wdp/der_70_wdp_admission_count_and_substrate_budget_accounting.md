---
id: "DER-70"
code: "WDP-ADMISSION-COUNT-AND-SUBSTRATE-BUDGET-ACCOUNTING"
title: "wdp_admission_count_and_substrate_budget_accounting"
stage: "06_wdp"
status: "DERIVED"
uuid: "f1d97053-27e7-58da-b076-ddefa8f588d5"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-33"
  - "DER-45"
children:
  - "IMG-06"
ledger_rows:
  - "N27"
  - "N28"
  - "OQ-08"
lean_module: "WitnessedDifference.AdmissionCount"
lean_theorems:
  - "every_step_potential_upper"
  - "every_step_mass_monotone"
  - "runs_compose"
  - "every_run_potential_upper"
  - "every_run_mass_monotone"
  - "from_empty_lower_bound"
  - "build_terms"
  - "build_r"
  - "build_s"
  - "remove_r_block"
  - "build_target"
  - "potential_is_exact_aggregate_minimum"
python_oracle: "code/python/src/wdp/genesis_bridges/admission_count.py"
test_tiers:
  unit: "code/python/tests/unit/test_genesis_bridges_unit.py"
  integration: "code/python/tests/integration/test_m5_genesis_bridges_pipeline.py"
  e2e: "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py"
  mutation: "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-70: Exact Admission Event Counting, Monotone Ledger Accumulation, and Budget Conservation Identities

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-70` (`WDP-ADMISSION-COUNT-AND-SUBSTRATE-BUDGET-ACCOUNTING`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
Constructive Lean 4.33.0 port of WitnessedDifference.AdmissionCount (12 theorems, zero sorry, zero Classical.choice): formalizes additive admission event counting across concatenated trace segments, establishing budget conservation initial_budget = remaining_budget + spent_admissions on accepted runs.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S5_additive_cost_target`, `M3_step_history_dynamics`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.AdmissionCount`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.AdmissionCount` (`lean4/WitnessedDifference/AdmissionCount.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/genesis_bridges/admission_count.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.AdmissionCount` (`12` checked declaration(s)) and the executable checks in `code/python/src/wdp/genesis_bridges/admission_count.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.AdmissionCount`
- **Source File**: `lean4/WitnessedDifference/AdmissionCount.lean`
- **Verification Receipt**: `docs/wdp_admission_count_verification.json`

### 2.2 Primary Declarations & Theorems
- `every_step_potential_upper`
- `every_step_mass_monotone`
- `runs_compose`
- `every_run_potential_upper`
- `every_run_mass_monotone`
- `from_empty_lower_bound`
- `build_terms`
- `build_r`
- `build_s`
- `remove_r_block`
- `build_target`
- `potential_is_exact_aggregate_minimum`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.AdmissionCount` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/genesis_bridges/admission_count.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.AdmissionCount` for which the target invariant fails in `code/python/src/wdp/genesis_bridges/admission_count.py`, or by a receipt hash mismatch in `docs/wdp_admission_count_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_genesis_bridges_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_m5_genesis_bridges_pipeline.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-04`, `DER-33`, `DER-45`
- **Downstream Children**: `IMG-06`
