---
id: "TFQ-0604"
code: "PGW-GS-002-SO-K-RIGIDITY"
title: "gs002-so-k-invariant-gauge-rigidity"
stage: "03_finite_obstruction"
status: "PROVED_LEAN"
uuid: "5a5ff0ed-22ff-574f-bbd6-f8e941f9c350"
parents:
  - "TFQ-0603"
children:
  - "TFQ-0605"
ledger_rows:
  - "GS002-A1"
lean_module: "ProjectionObstruction.GaugeRigidity.CycleQuotient"
lean_theorems:
  - "ProjectionObstruction.GaugeRigidity.closed_cycle_coboundary_zero"
  - "ProjectionObstruction.GaugeRigidity.cycle_circulation_gauge_invariance"
python_oracle: "code/python/src/gauge_selection/gs002_so_k.py"
test_tiers:
  unit: "code/python/tests/unit/test_gauge_selection_unit.py"
  integration: "code/python/tests/integration/test_gauge_selection_pipeline.py"
  e2e: "code/python/tests/e2e/test_tier1_feature_coverage.py"
  mutation: "code/python/tests/mutation/test_adversarial_float_firewall_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0604] gs002-so-k-invariant-gauge-rigidity

> **Stage**: `03_finite_obstruction` | **Status**: `PROVED_LEAN`  
> **UUID**: `5a5ff0ed-22ff-574f-bbd6-f8e941f9c350`  
> **Parent Derivation(s)**: TFQ-0603  
> **Lean 4 Correspondence**: `ProjectionObstruction.GaugeRigidity.CycleQuotient` (`lean4/ProjectionObstruction/GaugeRigidity/CycleQuotient.lean`)  
> **Python Mechanization**: `code/python/src/gauge_selection/gs002_so_k.py` (`compute_so_k_cycle_obstruction`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
SO(k)-invariant gauge rigidity, Euclidean stalks, and mixed l2/l1 norms.

### 1.2 Formal Mathematical Statement
Local SO(k) invariance forces local l2 Euclidean norms on stalks, while cycle-wise additivity selects outer l1 aggregation.

### 1.3 Admitted Structural Imports
- **Admitted**: Euclidean stalks R^k, orthogonal group SO(k), and simple graph cycles.

### 1.4 Governing Obligation
Formalize SO(k)-invariant gauge rigidity and closed-form cycle obstruction.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Decomposition into local Euclidean l2 stalks and global outer l1 cycle aggregation.
2. **What it does not support**: Non-compact gauge groups SL(k, R) or infinite-dimensional fibers.
3. **The narrowest defensible claim**: SO(k) stalk rotation invariance uniquely selects local l2 with outer l1 cycle summation.
4. **The next test needed**: Compute cycle obstruction on n-cycles under varying stalk dimensions k.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProjectionObstruction.GaugeRigidity.CycleQuotient`
- **Source File**: `lean4/ProjectionObstruction/GaugeRigidity/CycleQuotient.lean`

### 2.2 Primary Declarations & Theorems
- `ProjectionObstruction.GaugeRigidity.closed_cycle_coboundary_zero`
- `ProjectionObstruction.GaugeRigidity.cycle_circulation_gauge_invariance`

### 2.3 Axiom Audit & Proof Tactics
All declarations evaluate under standard Lean 4 foundations (`Quot.sound`, `propext`) with zero unproven placeholders (`sorry`), zero `admit`, and zero `Classical.choice`. Proofs evaluate constructively via `omega`, `decide`, or structural induction.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/gauge_selection/gs002_so_k.py`
- **Callable**: `compute_so_k_cycle_obstruction`

### 3.2 Algorithmic Complexity
O(n * k) for n-cycle evaluation with k-dimensional stalks.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Float conversion is rejected by runtime float firewalls (`require_fraction`). Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
An SO(k)-invariant stalk norm that is not a multiple of l2 refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Stalk norm with non-rotation-invariant quartic term.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_gauge_selection_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_gauge_selection_pipeline.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier1_feature_coverage.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_float_firewall_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0603
- **Outgoing Downstream Nodes**: TFQ-0605
