---
id: "TFQ-0690"
code: "WDP-CH19-EMPIRICAL-MODEL-CHSH-WITNESS"
title: "empirical-model-marginal-compatibility-and-chsh-separation"
stage: "06_wdp"
status: "DERIVED"
uuid: "1329b6e5-6327-5f69-b781-d5f3c168f036"
parents:
  - "TFQ-0689"
children:
  - "TFQ-0691"
ledger_rows:
  - "WDP-EXT-05"
lean_module: "WitnessedDifference.EmpiricalModel"
lean_theorems:
  - "marginal_global"
  - "compatible_of_global"
  - "sum_global"
  - "sum_global_mul"
  - "isGlobalSection_iff"
  - "not_noncontextual_of_strongly"
  - "freq_nonneg"
  - "sum_freq"
  - "adapt_eq_inr_iff"
  - "adapt_succeeds_iff"
  - "chsh_deterministic_le"
  - "noncontextual_of_global_table"
  - "noncontextual_iff_global_table"
  - "chsh_le_two_of_noncontextual"
  - "prWeight_nonneg"
  - "sum_prWeight"
  - "prWeight_eq_global"
  - "sum_prSigned"
  - "prBox_stronglyContextual"
  - "chsh_prBox"
  - "prBox_signed_not_nonneg"
  - "chsh_le_two_of_global_table"
  - "pr_box_packet_table"
python_oracle: "code/python/src/wdp/chapters/ch19_unpaid_interfaces.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# TFQ-0690: Empirical Model Marginal Compatibility And Chsh Separation

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `TFQ-0690` (`WDP-CH19-EMPIRICAL-MODEL-CHSH-WITNESS`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
Global table marginalization, no-signaling compatibility, and algebraic CHSH separation between deterministic local models and PR-box tables. Constructively formalized in Lean 4.33.0 module WitnessedDifference.EmpiricalModel across 23 checked declaration(s): marginal_global, compatible_of_global, sum_global, sum_global_mul, isGlobalSection_iff, not_noncontextual_of_strongly....

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.EmpiricalModel`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.EmpiricalModel` (`lean4/WitnessedDifference/EmpiricalModel.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/chapters/ch19_unpaid_interfaces.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.EmpiricalModel` (`23` checked declaration(s)) and the executable checks in `code/python/src/wdp/chapters/ch19_unpaid_interfaces.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.EmpiricalModel`
- **Source File**: `lean4/WitnessedDifference/EmpiricalModel.lean`
- **Verification Receipt**: `docs/wdp_empirical_model_verification.json`

### 2.2 Primary Declarations & Theorems
- `marginal_global`
- `compatible_of_global`
- `sum_global`
- `sum_global_mul`
- `isGlobalSection_iff`
- `not_noncontextual_of_strongly`
- `freq_nonneg`
- `sum_freq`
- `adapt_eq_inr_iff`
- `adapt_succeeds_iff`
- `chsh_deterministic_le`
- `noncontextual_of_global_table`
- `noncontextual_iff_global_table`
- `chsh_le_two_of_noncontextual`
- `prWeight_nonneg`
- `sum_prWeight`
- `prWeight_eq_global`
- `sum_prSigned`
- `prBox_stronglyContextual`
- `chsh_prBox`
- `prBox_signed_not_nonneg`
- `chsh_le_two_of_global_table`
- `pr_box_packet_table`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.EmpiricalModel` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/chapters/ch19_unpaid_interfaces.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.EmpiricalModel` for which the target invariant fails in `code/python/src/wdp/chapters/ch19_unpaid_interfaces.py`, or by a receipt hash mismatch in `docs/wdp_empirical_model_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `TFQ-0689`
- **Downstream Children**: `TFQ-0691`
