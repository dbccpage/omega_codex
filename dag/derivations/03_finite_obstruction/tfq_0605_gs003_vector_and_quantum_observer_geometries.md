---
id: "TFQ-0605"
code: "PGW-GS-003-OBSERVER-GEOMETRIES"
title: "gs003-vector-and-quantum-observer-geometries"
stage: "03_finite_obstruction"
status: "PROVED_LEAN"
uuid: "6925731d-797e-5550-a82b-a5d736b64281"
parents:
  - "TFQ-0604"
children:
  - "TFQ-0608"
ledger_rows:
  - "GS003-A1"
lean_module: "ProjectionObstruction.OperatorNorm.SchattenOrthogonal"
lean_theorems:
  - "ProjectionObstruction.OperatorNorm.SpectralProfile.schatten1_orthogonal_additive"
  - "ProjectionObstruction.OperatorNorm.SpectralProfile.schatten2_not_additive"
python_oracle: "code/python/src/gauge_selection/gs003_observer_geometries.py"
test_tiers:
  unit: "code/python/tests/unit/test_gauge_selection_unit.py"
  integration: "code/python/tests/integration/test_gauge_selection_pipeline.py"
  e2e: "code/python/tests/e2e/test_tier1_feature_coverage.py"
  mutation: "code/python/tests/mutation/test_adversarial_float_firewall_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0605] gs003-vector-and-quantum-observer-geometries

> **Stage**: `03_finite_obstruction` | **Status**: `PROVED_LEAN`  
> **UUID**: `6925731d-797e-5550-a82b-a5d736b64281`  
> **Parent Derivation(s)**: TFQ-0604  
> **Lean 4 Correspondence**: `ProjectionObstruction.OperatorNorm.SchattenOrthogonal` (`lean4/ProjectionObstruction/OperatorNorm/SchattenOrthogonal.lean`)  
> **Python Mechanization**: `code/python/src/gauge_selection/gs003_observer_geometries.py` (`benchmark_triangle_observer_geometries`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Non-scalar observer geometries, Schatten-norm operator bounds, and Helstrom quantum trace selection.

### 1.2 Formal Mathematical Statement
The Schatten 1-norm (trace norm) is strictly additive on orthogonal operators, whereas Schatten 2 and infinity norms fail orthogonal additivity.

### 1.3 Admitted Structural Imports
- **Admitted**: Finite spectral profiles, density matrices, and CPTP trace operations.

### 1.4 Governing Obligation
Demonstrate Schatten 1-norm orthogonal additivity and failure for other Schatten norms.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Unique orthogonal additivity of the trace norm for quantum state distinguishing.
2. **What it does not support**: Continuum von Neumann algebras or unbounded operators.
3. **The narrowest defensible claim**: Schatten 1-norm satisfies orthogonal additivity while Schatten 2 and operator norms exhibit strict cross-defects.
4. **The next test needed**: Evaluate Helstrom trace distance across non-orthogonal qubit pairs.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProjectionObstruction.OperatorNorm.SchattenOrthogonal`
- **Source File**: `lean4/ProjectionObstruction/OperatorNorm/SchattenOrthogonal.lean`

### 2.2 Primary Declarations & Theorems
- `ProjectionObstruction.OperatorNorm.SpectralProfile.schatten1_orthogonal_additive`
- `ProjectionObstruction.OperatorNorm.SpectralProfile.schatten2_not_additive`

### 2.3 Axiom Audit & Proof Tactics
All declarations evaluate under standard Lean 4 foundations (`Quot.sound`, `propext`) with zero unproven placeholders (`sorry`), zero `admit`, and zero `Classical.choice`. Proofs evaluate constructively via `omega`, `decide`, or structural induction.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/gauge_selection/gs003_observer_geometries.py`
- **Callable**: `benchmark_triangle_observer_geometries`

### 3.2 Algorithmic Complexity
O(d^3) singular value decomposition.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Float conversion is rejected by runtime float firewalls (`require_fraction`). Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Finding orthogonal operators where Schatten 2-norm is additive refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Two orthogonal matrix blocks where Schatten 2 squared sum differs from additive sum.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_gauge_selection_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_gauge_selection_pipeline.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier1_feature_coverage.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_float_firewall_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0604
- **Outgoing Downstream Nodes**: TFQ-0608
