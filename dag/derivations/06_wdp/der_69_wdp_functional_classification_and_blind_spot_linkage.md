---
id: "DER-69"
code: "WDP-FUNCTIONAL-CLASSIFICATION-AND-BLIND-SPOT-LINKAGE"
title: "wdp_functional_classification_and_blind_spot_linkage"
stage: "06_wdp"
status: "DERIVED"
uuid: "edc192ea-3de4-5063-88b4-3b40ee3bbee6"
parents:
  - "OWE-01"
  - "OWE-04"
  - "DER-39"
  - "DER-68"
children:
  - "IMG-10"
ledger_rows:
  - "N14"
  - "N15"
  - "OQ-06"
  - "RT-07"
lean_module: "WitnessedDifference.FunctionalClassification"
lean_theorems:
  - "no_blind_spot_linked"
  - "linked_stability"
  - "composed_report_linked"
  - "calibrated_linkage"
  - "linked_blind_spot"
  - "faithful_without_tolerance"
  - "injective_report_behavioral_minimal"
  - "identity_run"
  - "inactive_behavior_iff_report"
  - "singleton_identity"
  - "singleton_no_blind_spot"
rust_oracle: "code/rust/src/wdp/witness.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/core_witness.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-69: Decidable Functional Observer Classification, Zero-Tolerance Faithfulness, and Blind-Spot Linkage

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-69` (`WDP-FUNCTIONAL-CLASSIFICATION-AND-BLIND-SPOT-LINKAGE`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
Constructive Lean 4.33.0 port of WitnessedDifference.FunctionalClassification (11 theorems, zero sorry, zero Classical.choice): uses DecidableEq conditionals over BehavioralQuotient to show that zero-tolerance observers are faithful and that every single-frame blind spot is resolved by a linked continuation observer.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `M2_indexed_context_family`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.FunctionalClassification`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.FunctionalClassification` (`fm/lean/Math/WitnessedDifference/FunctionalClassification.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/witness.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.FunctionalClassification` (`11` checked declaration(s)) and the executable checks in `code/python/src/wdp/witness.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.FunctionalClassification`
- **Source File**: `fm/lean/Math/WitnessedDifference/FunctionalClassification.lean`
- **Verification Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_functional_classification_verification.json`

### 2.2 Primary Declarations & Theorems
- `no_blind_spot_linked`
- `linked_stability`
- `composed_report_linked`
- `calibrated_linkage`
- `linked_blind_spot`
- `faithful_without_tolerance`
- `injective_report_behavioral_minimal`
- `identity_run`
- `inactive_behavior_iff_report`
- `singleton_identity`
- `singleton_no_blind_spot`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.FunctionalClassification` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/witness.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.FunctionalClassification` for which the target invariant fails in `code/python/src/wdp/witness.py`, or by a receipt hash mismatch in `dag/derivations/06_wdp/evidence/lean_receipts/wdp_functional_classification_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_witness_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-04`, `DER-39`, `DER-68`
- **Downstream Children**: `IMG-10`
