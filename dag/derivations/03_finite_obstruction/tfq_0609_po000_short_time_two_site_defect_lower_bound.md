---
id: "TFQ-0609"
code: "PGW-PO-000-SHORT-TIME-BOUND"
title: "po000-short-time-two-site-defect-lower-bound"
stage: "03_finite_obstruction"
status: "PROVED_LEAN"
uuid: "af52b6c1-5a2a-5ddf-93b5-c6a1300fd5b6"
parents:
  - "TFQ-0600"
children:
  []
ledger_rows:
  - "PO000-T51"
lean_module: "ProjectionObstruction.Factorization.ShortTimeJets"
lean_theorems:
  - "ProjectionObstruction.Factorization.first_remainder"
  - "ProjectionObstruction.Factorization.integral_remainder_normalization"
python_oracle: "code/python/src/po/core.py"
test_tiers:
  unit: "code/python/tests/unit/test_po_core_unit.py"
  integration: "code/python/tests/integration/test_po_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_e2e_po000_full_lifecycle.py"
  mutation: "code/python/tests/mutation/test_adversarial_float_firewall_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0609] po000-short-time-two-site-defect-lower-bound

> **Stage**: `03_finite_obstruction` | **Status**: `PROVED_LEAN`  
> **UUID**: `af52b6c1-5a2a-5ddf-93b5-c6a1300fd5b6`  
> **Parent Derivation(s)**: TFQ-0600  
> **Lean 4 Correspondence**: `ProjectionObstruction.Factorization.ShortTimeJets` (`lean4/ProjectionObstruction/Factorization/ShortTimeJets.lean`)  
> **Python Mechanization**: `code/python/src/po/core.py` (`solve_exact_l1_lp`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Short-time two-site trace defect bound (Theorem 5.1 of Paper PO-000).

### 1.2 Formal Mathematical Statement
For Hamiltonian H with interaction norm g, the two-site trace defect satisfies D_e(t) >= nu_e t - 24 g^2 t^2 for small time t.

### 1.3 Admitted Structural Imports
- **Admitted**: Taylor jet expansions, rising factorials, and integral remainder formulas.

### 1.4 Governing Obligation
Derive the exact second-derivative remainder bound 24 g^2 for the two-site defect.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Rigorous quadratic lower bound on short-time trace defect growth.
2. **What it does not support**: Asymptotic long-time thermalization rates.
3. **The narrowest defensible claim**: The leading remainder constant for the two-site trace defect jet is exactly 24.
4. **The next test needed**: Evaluate Taylor jet remainder coefficients up to order 4.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProjectionObstruction.Factorization.ShortTimeJets`
- **Source File**: `lean4/ProjectionObstruction/Factorization/ShortTimeJets.lean`

### 2.2 Primary Declarations & Theorems
- `ProjectionObstruction.Factorization.first_remainder`
- `ProjectionObstruction.Factorization.integral_remainder_normalization`

### 2.3 Axiom Audit & Proof Tactics
All declarations evaluate under standard Lean 4 foundations (`Quot.sound`, `propext`) with zero unproven placeholders (`sorry`), zero `admit`, and zero `Classical.choice`. Proofs evaluate constructively via `omega`, `decide`, or structural induction.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/po/core.py`
- **Callable**: `solve_exact_l1_lp`

### 3.2 Algorithmic Complexity
O(1) arithmetic evaluation.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Float conversion is rejected by runtime float firewalls (`require_fraction`). Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
An empirical defect falling below nu_e t - 24 g^2 t^2 refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
State evolution under interaction exceeding declared norm bound g.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_po_core_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_po_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_e2e_po000_full_lifecycle.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_float_firewall_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0600
- **Outgoing Downstream Nodes**: None (terminal node in this stage)
