---
id: "TFQ-0603"
code: "PGW-GS-001-M-COMPATIBLE"
title: "gs001-m-compatible-gauge-classification"
stage: "03_finite_obstruction"
status: "PROVED_LEAN"
uuid: "50138024-010a-52be-9fb5-dcec5689dc2f"
parents:
  - "TFQ-0602"
children:
  - "TFQ-0604"
ledger_rows:
  - "GS001-A1"
lean_module: "ProjectionObstruction.GaugeRigidity.DiscreteCoordinateL1"
lean_theorems:
  - "ProjectionObstruction.GaugeRigidity.ce2_weighted_l1_not_uniform"
  - "ProjectionObstruction.GaugeRigidity.ce3_cross_edge_coupling_not_edge_local"
python_oracle: "code/python/src/gauge_selection/gs001_m_compatible.py"
test_tiers:
  unit: "code/python/tests/unit/test_gauge_selection_unit.py"
  integration: "code/python/tests/integration/test_gauge_selection_pipeline.py"
  e2e: "code/python/tests/e2e/test_tier1_feature_coverage.py"
  mutation: "code/python/tests/mutation/test_adversarial_float_firewall_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0603] gs001-m-compatible-gauge-classification

> **Stage**: `03_finite_obstruction` | **Status**: `PROVED_LEAN`  
> **UUID**: `50138024-010a-52be-9fb5-dcec5689dc2f`  
> **Parent Derivation(s)**: TFQ-0602  
> **Lean 4 Correspondence**: `ProjectionObstruction.GaugeRigidity.DiscreteCoordinateL1` (`lean4/ProjectionObstruction/GaugeRigidity/DiscreteCoordinateL1.lean`)  
> **Python Mechanization**: `code/python/src/gauge_selection/gs001_m_compatible.py` (`classify_m_compatible_gauge`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Banach presheaves, M-compatible gauge classification, and maximal symmetry endpoints.

### 1.2 Formal Mathematical Statement
Under maximal bounded-linear symmetry across transitive automorphism orbits, the M-compatible gauge norm collapses to uniform weighted l1.

### 1.3 Admitted Structural Imports
- **Admitted**: Graph automorphism groups and linear gauge transformations.

### 1.4 Governing Obligation
Classify M-compatible gauges and derive uniform l1 selection under transitive symmetry.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Uniform l1 weight selection from transitive automorphism group action.
2. **What it does not support**: Arbitrary non-symmetric graphs with irregular vertex degrees.
3. **The narrowest defensible claim**: On transitive graphs, M-compatibility and maximal linear symmetry force uniform edge weights.
4. **The next test needed**: Drop single symmetry axioms and verify relaxation to non-uniform weights.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProjectionObstruction.GaugeRigidity.DiscreteCoordinateL1`
- **Source File**: `lean4/ProjectionObstruction/GaugeRigidity/DiscreteCoordinateL1.lean`

### 2.2 Primary Declarations & Theorems
- `ProjectionObstruction.GaugeRigidity.ce2_weighted_l1_not_uniform`
- `ProjectionObstruction.GaugeRigidity.ce3_cross_edge_coupling_not_edge_local`

### 2.3 Axiom Audit & Proof Tactics
All declarations evaluate under standard Lean 4 foundations (`Quot.sound`, `propext`) with zero unproven placeholders (`sorry`), zero `admit`, and zero `Classical.choice`. Proofs evaluate constructively via `omega`, `decide`, or structural induction.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/gauge_selection/gs001_m_compatible.py`
- **Callable**: `classify_m_compatible_gauge`

### 3.2 Algorithmic Complexity
O(|Aut(G)| * |E|) group action verification.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Float conversion is rejected by runtime float firewalls (`require_fraction`). Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Non-uniform edge weights coexisting with transitive automorphism symmetry refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Weighted l1 gauge with distinct weights on a transitive graph.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_gauge_selection_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_gauge_selection_pipeline.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier1_feature_coverage.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_float_firewall_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0602
- **Outgoing Downstream Nodes**: TFQ-0604
