---
id: "TFQ-0602"
code: "PGW-GS-000-COORD-ADDITIVITY"
title: "gs000-coordinate-wise-additivity-and-local-l1-gauge"
stage: "03_finite_obstruction"
status: "PROVED_LEAN"
uuid: "b9f5ba54-4a1d-52bf-a260-712d2c695240"
parents:
  - "TFQ-0601"
children:
  - "TFQ-0603"
ledger_rows:
  - "GS000-A1"
  - "GS000-A2"
lean_module: "ProjectionObstruction.GaugeRigidity.DiscreteCoordinateL1"
lean_theorems:
  - "ProjectionObstruction.GaugeRigidity.ce1_quadratic_not_l1_scalar"
  - "ProjectionObstruction.GaugeRigidity.edge_uniformity_collapses_two_edge_l1"
python_oracle: "code/python/src/gauge_selection/gs000_coord_additivity.py"
test_tiers:
  unit: "code/python/tests/unit/test_gauge_selection_unit.py"
  integration: "code/python/tests/integration/test_gauge_selection_pipeline.py"
  e2e: "code/python/tests/e2e/test_tier1_feature_coverage.py"
  mutation: "code/python/tests/mutation/test_adversarial_float_firewall_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0602] gs000-coordinate-wise-additivity-and-local-l1-gauge

> **Stage**: `03_finite_obstruction` | **Status**: `PROVED_LEAN`  
> **UUID**: `b9f5ba54-4a1d-52bf-a260-712d2c695240`  
> **Parent Derivation(s)**: TFQ-0601  
> **Lean 4 Correspondence**: `ProjectionObstruction.GaugeRigidity.DiscreteCoordinateL1` (`lean4/ProjectionObstruction/GaugeRigidity/DiscreteCoordinateL1.lean`)  
> **Python Mechanization**: `code/python/src/gauge_selection/gs000_coord_additivity.py` (`verify_coordinate_additivity_axioms`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Coordinate-wise additivity Axioms H1 through H5 on finite graph cochains.

### 1.2 Formal Mathematical Statement
Axioms H1 through H5 uniquely force the local gauge norm to be the l1 norm; quadratic or p != 1 norms fail additivity or homogeneity.

### 1.3 Admitted Structural Imports
- **Admitted**: Finite graph cochain spaces and positive valuation norms.

### 1.4 Governing Obligation
Derive the unique selection of the local l1 gauge norm under coordinate additivity axioms.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Selection of the l1 norm from five constructive coordinate-wise additivity axioms.
2. **What it does not support**: Continuous Lp norms for non-integer p or infinite-dimensional sequence spaces.
3. **The narrowest defensible claim**: Axioms H1-H5 are satisfied by l1 norms and violated by l2 and l_infinity norms.
4. **The next test needed**: Test perturbed norms with quadratic cross-terms asserting axiom failure.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProjectionObstruction.GaugeRigidity.DiscreteCoordinateL1`
- **Source File**: `lean4/ProjectionObstruction/GaugeRigidity/DiscreteCoordinateL1.lean`

### 2.2 Primary Declarations & Theorems
- `ProjectionObstruction.GaugeRigidity.ce1_quadratic_not_l1_scalar`
- `ProjectionObstruction.GaugeRigidity.edge_uniformity_collapses_two_edge_l1`

### 2.3 Axiom Audit & Proof Tactics
All declarations evaluate under standard Lean 4 foundations (`Quot.sound`, `propext`) with zero unproven placeholders (`sorry`), zero `admit`, and zero `Classical.choice`. Proofs evaluate constructively via `omega`, `decide`, or structural induction.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/gauge_selection/gs000_coord_additivity.py`
- **Callable**: `verify_coordinate_additivity_axioms`

### 3.2 Algorithmic Complexity
O(k) basis vector evaluations.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Float conversion is rejected by runtime float firewalls (`require_fraction`). Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Finding a nonlinear norm satisfying Axioms H1 through H5 refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Quadratic gauge x^2 + y^2 failing disjoint additivity.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_gauge_selection_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_gauge_selection_pipeline.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier1_feature_coverage.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_float_firewall_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0601
- **Outgoing Downstream Nodes**: TFQ-0603
