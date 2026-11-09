---
id: "TFQ-0322"
code: "PGW-FO-EXTRA-DATA-OBSERVER-GAUGE"
title: "carrier-comparison-residual-and-observer-gauge-extra-data"
stage: "03_finite_obstruction"
status: "SOURCE_RECORD"
uuid: "1dc9e1df-ccc7-516e-9997-3c086b257006"
parents:
  - "TFQ-0321"
children:
  - "TFQ-0323"
ledger_rows:
  - "FO-S000-05"
lean_module: "ProjectionObstruction.GaugeRigidity.DiscreteCoordinateL1"
lean_theorems:
  - "ProjectionObstruction.GaugeRigidity.edge_uniformity_collapses_two_edge_l1"
  - "ProjectionObstruction.GaugeRigidity.list_weighted_sum_uniform"
python_oracle: "code/python/src/gauge_selection/gs000_coord_additivity.py"
test_tiers:
  unit: "code/python/tests/unit/test_gauge_selection_unit.py"
  integration: "code/python/tests/integration/test_gauge_selection_pipeline.py"
  e2e: "code/python/tests/e2e/test_tier3_pairwise_combinations.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0322] carrier-comparison-residual-and-observer-gauge-extra-data

> **Stage**: `03_finite_obstruction` | **Status**: `SOURCE_RECORD`  
> **UUID**: `1dc9e1df-ccc7-516e-9997-3c086b257006`  
> **Parent Derivation(s)**: TFQ-0321  
> **Lean 4 Correspondence**: `ProjectionObstruction.GaugeRigidity.DiscreteCoordinateL1` (`lean4/ProjectionObstruction/GaugeRigidity/DiscreteCoordinateL1.lean`)  
> **Python Mechanization**: `code/python/src/gauge_selection/gs000_coord_additivity.py` (`verify_coordinate_additivity_axioms`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Carrier comparison, residual vectors, and observer gauges declared as separate data layers.

### 1.2 Formal Mathematical Statement
A comparison residual cochain R is independent of the choice of gauge potential until an explicit observer gauge is chosen.

### 1.3 Admitted Structural Imports
- **Admitted**: Cochain spaces C^1, coboundary operator d_0, and positive weight assignments.

### 1.4 Governing Obligation
Treat comparison residual and observer gauge as distinct mathematical data.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Separation of raw cochain differences from gauge-fixed representative measurements.
2. **What it does not support**: Inherent preferred gauge potentials without explicit observer declaration.
3. **The narrowest defensible claim**: Cochain equivalence classes [H] contain multiple gauge representatives differing by coboundaries.
4. **The next test needed**: Change gauge representative and verify invariance of the quotient class.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProjectionObstruction.GaugeRigidity.DiscreteCoordinateL1`
- **Source File**: `lean4/ProjectionObstruction/GaugeRigidity/DiscreteCoordinateL1.lean`

### 2.2 Primary Declarations & Theorems
- `ProjectionObstruction.GaugeRigidity.edge_uniformity_collapses_two_edge_l1`
- `ProjectionObstruction.GaugeRigidity.list_weighted_sum_uniform`

### 2.3 Axiom Audit & Proof Tactics
All declarations evaluate under standard Lean 4 foundations (`Quot.sound`, `propext`) with zero unproven placeholders (`sorry`), zero `admit`, and zero `Classical.choice`. Proofs evaluate constructively via `omega`, `decide`, or structural induction.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/gauge_selection/gs000_coord_additivity.py`
- **Callable**: `verify_coordinate_additivity_axioms`

### 3.2 Algorithmic Complexity
O(|E|) vector addition.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Float conversion is rejected by runtime float firewalls (`require_fraction`). Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
An observer-dependent gauge altering the intrinsic quotient class refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Attempting to deduce an observer gauge from carrier topology alone.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_gauge_selection_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_gauge_selection_pipeline.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier3_pairwise_combinations.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0321
- **Outgoing Downstream Nodes**: TFQ-0323
