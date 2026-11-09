---
id: "DER-77"
code: "WDP-COUNTING-ACCOUNT-CEILING-FOUR-AND-DEFECT"
title: "wdp_counting_account_ceiling_four_and_defect"
stage: "06_wdp"
status: "DERIVED"
uuid: "326d3c9d-f0bc-5add-bdf3-1be44f63944c"
parents:
  - "OWE-01"
  - "OWE-03"
  - "DER-76"
  - "DER-48"
children:
  - "DER-79"
ledger_rows:
  - "N20"
  - "RT-11"
lean_module: "WitnessedDifference.CountingFailure"
lean_theorems:
  - "tbl_nonneg"
  - "tbl_normalised"
  - "marginal_first"
  - "marginal_second"
  - "readout_reaches_four"
  - "counting_defect_two_sector"
python_oracle: "code/python/src/wdp/chapters/ch08_multiplicity_weight.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_06_to_11_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-77: Two-Setting Counting Readout Reaches Algebraic Ceiling 4 with +4 Capacity Defect

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-77` (`WDP-COUNTING-ACCOUNT-CEILING-FOUR-AND-DEFECT`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
Constructive Lean 4.33.0 formalization in WitnessedDifference.CountingFailure (Slice S2, 6 theorems, zero placeholders, zero Classical.choice): exhibits an explicit two-setting integer table over declared denominator 4 with nonnegative entries, normalised totals, and even marginals that reaches four-probe total 16/4 = 4, alongside the +4 two-sector counting capacity defect (tbl_nonneg, tbl_normalised, marginal_first, marginal_second, readout_reaches_four, counting_defect_two_sector).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S5_additive_cost_target`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.CountingFailure`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.CountingFailure` (`lean4/WitnessedDifference/CountingFailure.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/chapters/ch08_multiplicity_weight.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.CountingFailure` (`6` checked declaration(s)) and the executable checks in `code/python/src/wdp/chapters/ch08_multiplicity_weight.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.CountingFailure`
- **Source File**: `lean4/WitnessedDifference/CountingFailure.lean`
- **Verification Receipt**: `docs/wdp_counting_failure_verification.json`

### 2.2 Primary Declarations & Theorems
- `tbl_nonneg`
- `tbl_normalised`
- `marginal_first`
- `marginal_second`
- `readout_reaches_four`
- `counting_defect_two_sector`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.CountingFailure` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/chapters/ch08_multiplicity_weight.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.CountingFailure` for which the target invariant fails in `code/python/src/wdp/chapters/ch08_multiplicity_weight.py`, or by a receipt hash mismatch in `docs/wdp_counting_failure_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_canonical_chapters_06_to_11_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `DER-76`, `DER-48`
- **Downstream Children**: `DER-79`
