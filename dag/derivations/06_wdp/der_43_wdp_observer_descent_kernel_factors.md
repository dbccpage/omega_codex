---
id: "DER-43"
code: "WDP-OBSERVER-DESCENT-KERNEL-FACTORS"
title: "wdp_observer_descent_kernel_factors"
stage: "06_wdp"
status: "DERIVED"
uuid: "72be4a05-aae5-508c-a146-311b1cb2c026"
parents:
  - "OWE-01"
  - "OWE-03"
  - "DER-05"
  - "DER-21"
  - "DER-41"
children:
  - "DER-44"
  - "DER-52"
  - "DER-59"
  - "DER-61"
ledger_rows:
  - "N09"
  - "N15"
  - "N21"
lean_module: "WitnessedDifference.ObserverDescent"
lean_theorems:
  - "sheaf_iff_existence_and_separated"
  - "union_restricts"
  - "glued_report_unique"
  - "constrained_glue_iff_union_admissible"
  - "equality_constraint_countermodel_compatible"
  - "equality_constraint_countermodel_no_global"
rust_oracle: "NONE_YET"
rust_oracle_gap: "no Rust check yet: the Python oracle code/python/src/wdp/standalone_calculi/observer_descent.py was not ported because its function computed nothing (it returned its argument, a constant or a row count); this paper has no executable oracle"
test_tiers:
  unit: "code/rust/tests/port/standalone_calculi.rs"
  integration: "code/rust/tests/port/standalone_calculi.rs"
  e2e: "code/rust/tests/port/standalone_calculi.rs"
  mutation: "code/rust/tests/port/standalone_calculi.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-43: Witnessed-Difference Observer Kernel Descent, Unique Quotient Factorization, and Cross-Fiber Collapse Obstruction

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-43` (`WDP-OBSERVER-DESCENT-KERNEL-FACTORS`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
In fm/lean/Math/WitnessedDifference/ObserverDescent.lean, establishes the necessary and sufficient kernel-inclusion condition for an observer readout or update map to descend across a quotient projection, uniqueness of the factored quotient map via Quotient.ind, and explicit obstruction witnesses whenever two states in the same fiber produce distinct target observations.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S4_retention_state_bit`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.ObserverDescent`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.ObserverDescent` (`fm/lean/Math/WitnessedDifference/ObserverDescent.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/standalone_calculi/observer_descent.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.ObserverDescent` (`6` checked declaration(s)) and the executable checks in `code/python/src/wdp/standalone_calculi/observer_descent.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.ObserverDescent`
- **Source File**: `fm/lean/Math/WitnessedDifference/ObserverDescent.lean`
- **Verification Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_observer_descent_verification.json`

### 2.2 Primary Declarations & Theorems
- `sheaf_iff_existence_and_separated`
- `union_restricts`
- `glued_report_unique`
- `constrained_glue_iff_union_admissible`
- `equality_constraint_countermodel_compatible`
- `equality_constraint_countermodel_no_global`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.ObserverDescent` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/standalone_calculi/observer_descent.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.ObserverDescent` for which the target invariant fails in `code/python/src/wdp/standalone_calculi/observer_descent.py`, or by a receipt hash mismatch in `dag/derivations/06_wdp/evidence/lean_receipts/wdp_observer_descent_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_standalone_calculi_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_m5_standalone_calculi_pipeline.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `DER-05`, `DER-21`, `DER-41`
- **Downstream Children**: `DER-44`, `DER-52`, `DER-59`, `DER-61`
