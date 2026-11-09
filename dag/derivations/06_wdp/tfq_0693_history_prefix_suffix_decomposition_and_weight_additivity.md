---
id: "TFQ-0693"
code: "WDP-CORE-HISTORY-DECOMPOSITION"
title: "history-prefix-suffix-decomposition-and-weight-additivity"
stage: "06_wdp"
status: "DERIVED"
uuid: "a1abddd5-af7b-50a3-afb1-8c82f95f7a55"
parents:
  - "TFQ-0692"
children:
  - "TFQ-0694"
ledger_rows:
  - "WDP-EXT-08"
lean_module: "WitnessedDifference.History"
lean_theorems:
  - "decomposeAt_reconstruct"
  - "historyWeight_append"
python_oracle: "code/python/src/wdp/chapters/ch17_weighted_histories.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_12_to_17_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# TFQ-0693: History Prefix Suffix Decomposition And Weight Additivity

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `TFQ-0693` (`WDP-CORE-HISTORY-DECOMPOSITION`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
Exact list prefix-suffix reconstruction and additive step-weight homomorphism across finite event histories. Constructively formalized in Lean 4.33.0 module WitnessedDifference.History across 2 checked declaration(s): decomposeAt_reconstruct, historyWeight_append.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.History`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.History` (`lean4/WitnessedDifference/History.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/chapters/ch17_weighted_histories.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.History` (`2` checked declaration(s)) and the executable checks in `code/python/src/wdp/chapters/ch17_weighted_histories.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.History`
- **Source File**: `lean4/WitnessedDifference/History.lean`
- **Verification Receipt**: `docs/wdp_history_verification.json`

### 2.2 Primary Declarations & Theorems
- `decomposeAt_reconstruct`
- `historyWeight_append`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.History` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/chapters/ch17_weighted_histories.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.History` for which the target invariant fails in `code/python/src/wdp/chapters/ch17_weighted_histories.py`, or by a receipt hash mismatch in `docs/wdp_history_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_canonical_chapters_12_to_17_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `TFQ-0692`
- **Downstream Children**: `TFQ-0694`
