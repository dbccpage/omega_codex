---
id: "TFQ-0700"
code: "WDP-CH13-TOLERANCE-ADAPTER-PSEUDOMETRIC"
title: "tolerance-adapter-pseudometric-laws-and-non-transitivity"
stage: "06_wdp"
status: "DERIVED"
uuid: "3c05ca77-2cab-522f-9fc2-5bb6c49d6ddd"
parents:
  - "TFQ-0699"
children:
  - "TFQ-0701"
ledger_rows:
  - "WDP-EXT-15"
lean_module: "WitnessedDifference.ToleranceAdapter"
lean_theorems:
  - "absRat_nonneg"
  - "absRat_eq_zero_iff"
  - "absRat_add_le"
  - "absRat_neg_sub"
  - "pairDefect_nonneg"
  - "pairDefect_eq_zero_iff"
  - "isTolerant_zero_iff"
  - "IsTolerant_mono"
  - "marginal_sub"
  - "l1_marginal_le"
  - "tolerant_of_within"
  - "sum_fibreMass"
  - "repairWeight_nonneg"
  - "fibreMass_repair"
  - "l1_repair"
  - "marginal_transport"
  - "restrict_extend"
  - "sum_avgMarginal"
  - "exists_repair"
  - "two_context_tolerance_iff"
  - "adaptTol_eq_inr_iff"
  - "adaptTol_succeeds_iff"
  - "adaptTol_mono"
  - "adaptTol_zero_iff_adapt"
  - "tolerant_adapter_signature"
rust_oracle: "code/rust/src/wdp_standalone_calculi/witnessed_reasoning.rs"
test_tiers:
  unit: "code/rust/tests/port/standalone_calculi.rs"
  integration: "code/rust/tests/port/standalone_calculi.rs"
  e2e: "code/rust/tests/port/standalone_calculi.rs"
  mutation: "code/rust/tests/port/standalone_calculi.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# TFQ-0700: Tolerance Adapter Pseudometric Laws And Non Transitivity

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `TFQ-0700` (`WDP-CH13-TOLERANCE-ADAPTER-PSEUDOMETRIC`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
Reflexivity and symmetry of threshold tolerance relations, additive slack composition, and counterexamples to naive transitivity. Constructively formalized in Lean 4.33.0 module WitnessedDifference.ToleranceAdapter across 25 checked declaration(s): absRat_nonneg, absRat_eq_zero_iff, absRat_add_le, absRat_neg_sub, pairDefect_nonneg, pairDefect_eq_zero_iff....

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.ToleranceAdapter`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.ToleranceAdapter` (`fm/lean/Math/WitnessedDifference/ToleranceAdapter.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/standalone_calculi/witnessed_reasoning.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.ToleranceAdapter` (`25` checked declaration(s)) and the executable checks in `code/python/src/wdp/standalone_calculi/witnessed_reasoning.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.ToleranceAdapter`
- **Source File**: `fm/lean/Math/WitnessedDifference/ToleranceAdapter.lean`
- **Verification Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_tolerance_adapter_verification.json`

### 2.2 Primary Declarations & Theorems
- `absRat_nonneg`
- `absRat_eq_zero_iff`
- `absRat_add_le`
- `absRat_neg_sub`
- `pairDefect_nonneg`
- `pairDefect_eq_zero_iff`
- `isTolerant_zero_iff`
- `IsTolerant_mono`
- `marginal_sub`
- `l1_marginal_le`
- `tolerant_of_within`
- `sum_fibreMass`
- `repairWeight_nonneg`
- `fibreMass_repair`
- `l1_repair`
- `marginal_transport`
- `restrict_extend`
- `sum_avgMarginal`
- `exists_repair`
- `two_context_tolerance_iff`
- `adaptTol_eq_inr_iff`
- `adaptTol_succeeds_iff`
- `adaptTol_mono`
- `adaptTol_zero_iff_adapt`
- `tolerant_adapter_signature`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.ToleranceAdapter` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/standalone_calculi/witnessed_reasoning.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.ToleranceAdapter` for which the target invariant fails in `code/python/src/wdp/standalone_calculi/witnessed_reasoning.py`, or by a receipt hash mismatch in `dag/derivations/06_wdp/evidence/lean_receipts/wdp_tolerance_adapter_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_standalone_calculi_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `TFQ-0699`
- **Downstream Children**: `TFQ-0701`
