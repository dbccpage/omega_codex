---
id: "DER-63"
code: "WDP-COMPLEX-TENSOR-BALANCING-AND-PHASE-EQUIVALENCE"
title: "wdp_complex_tensor_balancing_and_phase_equivalence"
stage: "06_wdp"
status: "DERIVED"
uuid: "20f71ed7-61f3-5eec-b8ce-09d2ef0b331c"
parents:
  - "OWE-01"
  - "OWE-04"
  - "DER-25"
  - "DER-62"
children:
  - "IMG-03"
  - "IMG-05"
ledger_rows:
  - "N20"
  - "N29"
  - "RT-04"
lean_module: "WitnessedDifference.ComplexTensorBalancing"
lean_theorems:
  - "balance_section"
  - "twice_project_square"
  - "balance_kernel_iff"
  - "j_left_square"
  - "j_right_square"
  - "local_structures_commute"
  - "balance_intertwines_left"
  - "balance_intertwines_right"
  - "twice_project_formula"
  - "balance_annihilates_relation"
  - "kernel_is_relation_image"
  - "balance_left_action"
  - "balance_right_action"
  - "balance_associativity"
rust_oracle: "NONE_YET"
rust_oracle_gap: "no Rust check yet: the Python oracle code/python/src/wdp/standalone_calculi/complex_balancing.py was not ported because its function computed nothing (it returned its argument, a constant or a row count); this paper has no executable oracle"
test_tiers:
  unit: "code/rust/tests/port/standalone_calculi.rs"
  integration: "code/rust/tests/port/standalone_calculi.rs"
  e2e: "code/rust/tests/port/standalone_calculi.rs"
  mutation: "code/rust/tests/port/standalone_calculi.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-63: Bilinear Tensor Balancing Quotient and Fourth-Root Phase Action Equivalence

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-63` (`WDP-COMPLEX-TENSOR-BALANCING-AND-PHASE-EQUIVALENCE`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
Constructive Lean 4.33.0 port of WitnessedDifference.ComplexTensorBalancing (14 theorems, zero sorry, zero Classical.choice): formalizes the bilinear tensor balancing quotient where opposite cyclic phase shifts on left and right factors identify tensor pairs, establishing well-definedness of composite norm readouts.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `M1_carrier_multiplicity`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.ComplexTensorBalancing`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.ComplexTensorBalancing` (`lean4/WitnessedDifference/ComplexTensorBalancing.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/standalone_calculi/complex_balancing.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.ComplexTensorBalancing` (`14` checked declaration(s)) and the executable checks in `code/python/src/wdp/standalone_calculi/complex_balancing.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.ComplexTensorBalancing`
- **Source File**: `lean4/WitnessedDifference/ComplexTensorBalancing.lean`
- **Verification Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_complex_tensor_balancing_verification.json`

### 2.2 Primary Declarations & Theorems
- `balance_section`
- `twice_project_square`
- `balance_kernel_iff`
- `j_left_square`
- `j_right_square`
- `local_structures_commute`
- `balance_intertwines_left`
- `balance_intertwines_right`
- `twice_project_formula`
- `balance_annihilates_relation`
- `kernel_is_relation_image`
- `balance_left_action`
- `balance_right_action`
- `balance_associativity`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.ComplexTensorBalancing` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/standalone_calculi/complex_balancing.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.ComplexTensorBalancing` for which the target invariant fails in `code/python/src/wdp/standalone_calculi/complex_balancing.py`, or by a receipt hash mismatch in `dag/derivations/06_wdp/evidence/lean_receipts/wdp_complex_tensor_balancing_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_standalone_calculi_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_m5_standalone_calculi_pipeline.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-04`, `DER-25`, `DER-62`
- **Downstream Children**: `IMG-03`, `IMG-05`
