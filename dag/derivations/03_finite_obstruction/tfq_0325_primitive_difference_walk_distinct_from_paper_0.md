---
id: "TFQ-0325"
code: "PGW-FO-PD-DISTINCT-FROM-P0"
title: "primitive-difference-walk-distinct-from-paper-0"
stage: "03_finite_obstruction"
status: "OPEN_OBLIGATION"
uuid: "254c02f6-a6c9-5ecc-acfb-53d7b4318187"
parents:
  - "TFQ-0324"
children:
  - "TFQ-0326"
ledger_rows:
  - "FO-S000-08"
lean_module: "ProjectionObstruction.Factorization.AuthorizationBoundary"
lean_theorems:
  - "ProjectionObstruction.Factorization.extra_recovers_negative"
  - "ProjectionObstruction.Factorization.negative_model"
python_oracle: "code/python/src/po/receipts.py"
test_tiers:
  unit: "code/python/tests/unit/test_po_core_unit.py"
  integration: "code/python/tests/integration/test_po_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier1_feature_coverage.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0325] primitive-difference-walk-distinct-from-paper-0

> **Stage**: `03_finite_obstruction` | **Status**: `OPEN_OBLIGATION`  
> **UUID**: `254c02f6-a6c9-5ecc-acfb-53d7b4318187`  
> **Parent Derivation(s)**: TFQ-0324  
> **Lean 4 Correspondence**: `ProjectionObstruction.Factorization.AuthorizationBoundary` (`lean4/ProjectionObstruction/Factorization/AuthorizationBoundary.lean`)  
> **Python Mechanization**: `code/python/src/po/receipts.py` (`verify_lean_receipt_file`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Distinction between the Primitive Difference walk and Paper PO-000 authorization boundaries.

### 1.2 Formal Mathematical Statement
The Primitive Difference walk tracks minimal carrier state transitions, whereas Paper PO-000 establishes the factorized state projection obstruction calculus.

### 1.3 Admitted Structural Imports
- **Admitted**: Transition event traces and operator projection algebras.

### 1.4 Governing Obligation
Do not treat the Primitive Difference walk as identical to Paper PO-000.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Boundary isolation between low-level state distinction and high-level operator obstruction.
2. **What it does not support**: Direct collapse of operator dynamics into sequential boolean walks.
3. **The narrowest defensible claim**: State transition walks and normal operator projections constitute separate formal stages.
4. **The next test needed**: Verify distinct schemas and validation rules across stage boundaries.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProjectionObstruction.Factorization.AuthorizationBoundary`
- **Source File**: `lean4/ProjectionObstruction/Factorization/AuthorizationBoundary.lean`

### 2.2 Primary Declarations & Theorems
- `ProjectionObstruction.Factorization.extra_recovers_negative`
- `ProjectionObstruction.Factorization.negative_model`

### 2.3 Axiom Audit & Proof Tactics
All declarations evaluate under standard Lean 4 foundations (`Quot.sound`, `propext`) with zero unproven placeholders (`sorry`), zero `admit`, and zero `Classical.choice`. Proofs evaluate constructively via `omega`, `decide`, or structural induction.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/po/receipts.py`
- **Callable**: `verify_lean_receipt_file`

### 3.2 Algorithmic Complexity
O(1) structural verification.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Float conversion is rejected by runtime float firewalls (`require_fraction`). Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Conflating state sequence transitions with normal operator residuals refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Attempting to compute operator Schatten norms directly from boolean transition events.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_po_core_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_po_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier1_feature_coverage.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0324
- **Outgoing Downstream Nodes**: TFQ-0326
