---
id: "TFQ-0607"
code: "PGW-PO-034-HIGHER-CELL"
title: "po034-higher-cell-cochain-projection-and-retraction"
stage: "03_finite_obstruction"
status: "PROVED_LEAN"
uuid: "ec3ce5d6-b2ab-5745-8c5c-13418eee6aea"
parents:
  - "TFQ-0600"
children:
  []
ledger_rows:
  - "PO034-A1"
lean_module: "ProjectionObstruction.HigherCell.Theorem41_Idempotence"
lean_theorems:
  - "ProjectionObstruction.HigherCell.theorem41_marginal_preservation"
  - "ProjectionObstruction.HigherCell.theorem41_idempotence"
python_oracle: "code/python/src/po/higher_cell.py"
test_tiers:
  unit: "code/python/tests/unit/test_po_higher_cell_unit.py"
  integration: "code/python/tests/integration/test_po_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier1_feature_coverage.py"
  mutation: "code/python/tests/mutation/test_adversarial_float_firewall_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0607] po034-higher-cell-cochain-projection-and-retraction

> **Stage**: `03_finite_obstruction` | **Status**: `PROVED_LEAN`  
> **UUID**: `ec3ce5d6-b2ab-5745-8c5c-13418eee6aea`  
> **Parent Derivation(s)**: TFQ-0600  
> **Lean 4 Correspondence**: `ProjectionObstruction.HigherCell.Theorem41_Idempotence` (`lean4/ProjectionObstruction/HigherCell/Theorem41_Idempotence.lean`)  
> **Python Mechanization**: `code/python/src/po/higher_cell.py` (`HigherCellOperatorSpace`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Higher-cell product retractions, simplicial bicomplexes, and 1-local operator isolation.

### 1.2 Formal Mathematical Statement
The oblique tangent projector P_sigma preserves all single-site marginals exactly, is idempotent P_sigma(P_sigma(Z)) = P_sigma(Z), and annihilates 1-local variations Q_sigma(iota_v u) = 0.

### 1.3 Admitted Structural Imports
- **Admitted**: Abstract additive perturbation spaces and single-site trace/embedding maps.

### 1.4 Governing Obligation
Formalize marginal preservation, idempotence, and 1-local operator isolation on higher simplices.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Exact isolation of 1-local perturbations from normal projection residuals on k-simplices.
2. **What it does not support**: Continuous manifold retractions on curved infinite-dimensional state manifolds.
3. **The narrowest defensible claim**: P_sigma preserves single-site marginals and annihilates all 1-local operator variations.
4. **The next test needed**: Evaluate projector idempotence on 4-simplex operator spaces.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProjectionObstruction.HigherCell.Theorem41_Idempotence`
- **Source File**: `lean4/ProjectionObstruction/HigherCell/Theorem41_Idempotence.lean`

### 2.2 Primary Declarations & Theorems
- `ProjectionObstruction.HigherCell.theorem41_marginal_preservation`
- `ProjectionObstruction.HigherCell.theorem41_idempotence`

### 2.3 Axiom Audit & Proof Tactics
All declarations evaluate under standard Lean 4 foundations (`Quot.sound`, `propext`) with zero unproven placeholders (`sorry`), zero `admit`, and zero `Classical.choice`. Proofs evaluate constructively via `omega`, `decide`, or structural induction.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/po/higher_cell.py`
- **Callable**: `HigherCellOperatorSpace`

### 3.2 Algorithmic Complexity
O(k^2) trace-embedding compositions for k-simplex.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Float conversion is rejected by runtime float firewalls (`require_fraction`). Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
A 1-local perturbation generating a non-zero normal residual refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Perturbation with non-zero 2-local correlation coupling sites.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_po_core_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_po_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier1_feature_coverage.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_float_firewall_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0600
- **Outgoing Downstream Nodes**: None (terminal node in this stage)
