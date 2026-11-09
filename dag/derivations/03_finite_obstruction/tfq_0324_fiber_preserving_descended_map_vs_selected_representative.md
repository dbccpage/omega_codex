---
id: "TFQ-0324"
code: "PGW-FO-FIBER-PRESERVING-MAP"
title: "fiber-preserving-descended-map-vs-selected-representative"
stage: "03_finite_obstruction"
status: "SOURCE_RECORD"
uuid: "b8232100-12ab-50bf-b4a3-d56f8b55e13f"
parents:
  - "TFQ-0323"
children:
  - "TFQ-0325"
ledger_rows:
  - "FO-S000-07"
lean_module: "ProjectionObstruction.Factorization.AuthorizationBoundary"
lean_theorems:
  - "ProjectionObstruction.Factorization.report_decision_if_fiber_constant"
  - "ProjectionObstruction.Factorization.positive_model"
python_oracle: "code/python/src/po/core.py"
test_tiers:
  unit: "code/python/tests/unit/test_po_core_unit.py"
  integration: "code/python/tests/integration/test_po_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier1_feature_coverage.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0324] fiber-preserving-descended-map-vs-selected-representative

> **Stage**: `03_finite_obstruction` | **Status**: `SOURCE_RECORD`  
> **UUID**: `b8232100-12ab-50bf-b4a3-d56f8b55e13f`  
> **Parent Derivation(s)**: TFQ-0323  
> **Lean 4 Correspondence**: `ProjectionObstruction.Factorization.AuthorizationBoundary` (`lean4/ProjectionObstruction/Factorization/AuthorizationBoundary.lean`)  
> **Python Mechanization**: `code/python/src/po/core.py` (`Accepted`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Descended quotient maps versus arbitrary element selections.

### 1.2 Formal Mathematical Statement
A function f : X -> Y descends to the quotient X/~ if and only if f is constant on every equivalence class (FiberConstant).

### 1.3 Admitted Structural Imports
- **Admitted**: Equivalence relations and quotient projections.

### 1.4 Governing Obligation
Distinguish fiber-preserving descended maps from contingent choices of representatives.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Well-definedness criterion for maps descending to quotient spaces.
2. **What it does not support**: Descent of non-constant functions without modifier terms.
3. **The narrowest defensible claim**: A function descends to a quotient space precisely when it is constant on fibers.
4. **The next test needed**: Feed non-fiber-constant function to quotient constructor and assert refusal.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProjectionObstruction.Factorization.AuthorizationBoundary`
- **Source File**: `lean4/ProjectionObstruction/Factorization/AuthorizationBoundary.lean`

### 2.2 Primary Declarations & Theorems
- `ProjectionObstruction.Factorization.report_decision_if_fiber_constant`
- `ProjectionObstruction.Factorization.positive_model`

### 2.3 Axiom Audit & Proof Tactics
All declarations evaluate under standard Lean 4 foundations (`Quot.sound`, `propext`) with zero unproven placeholders (`sorry`), zero `admit`, and zero `Classical.choice`. Proofs evaluate constructively via `omega`, `decide`, or structural induction.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/po/core.py`
- **Callable**: `Accepted`

### 3.2 Algorithmic Complexity
O(|X|^2) fiber pairwise check.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Float conversion is rejected by runtime float firewalls (`require_fraction`). Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
A non-constant function descending well-definedly to a quotient refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Attempting to descend the identity map through an indiscrete equivalence relation.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_po_core_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_po_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier1_feature_coverage.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0323
- **Outgoing Downstream Nodes**: TFQ-0325
