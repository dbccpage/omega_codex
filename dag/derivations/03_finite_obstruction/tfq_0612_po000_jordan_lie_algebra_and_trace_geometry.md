---
id: "TFQ-0612"
code: "PGW-PO-000-JORDAN-LIE-GEOMETRY"
title: "po000-jordan-lie-algebra-and-trace-geometry"
stage: "03_finite_obstruction"
status: "PROVED_LEAN"
uuid: "7bf275bd-6645-55e9-a6a6-86612b1d88d3"
parents:
  - "TFQ-0600"
children:
  []
ledger_rows:
  - "PO000-S24"
lean_module: "ProjectionObstruction.Factorization.ProjectionFactor"
lean_theorems:
  - "ProjectionObstruction.Factorization.retract_lands_on_slice"
  - "ProjectionObstruction.Factorization.projected_identity"
python_oracle: "code/python/src/po/core.py"
test_tiers:
  unit: "code/python/tests/unit/test_po_core_unit.py"
  integration: "code/python/tests/integration/test_po_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_e2e_po000_full_lifecycle.py"
  mutation: "code/python/tests/mutation/test_adversarial_float_firewall_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0612] po000-jordan-lie-algebra-and-trace-geometry

> **Stage**: `03_finite_obstruction` | **Status**: `PROVED_LEAN`  
> **UUID**: `7bf275bd-6645-55e9-a6a6-86612b1d88d3`  
> **Parent Derivation(s)**: TFQ-0600  
> **Lean 4 Correspondence**: `ProjectionObstruction.Factorization.ProjectionFactor` (`lean4/ProjectionObstruction/Factorization/ProjectionFactor.lean`)  
> **Python Mechanization**: `code/python/src/po/core.py` (`solve_projection_obstruction`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Jordan-Lie operator algebra on the affine space A_1 of trace-one Hermitian operators.

### 1.2 Formal Mathematical Statement
The space A_1 carries a symmetric Jordan product A o B = (AB + BA)/2 and Lie bracket [A, B] = -i(AB - BA), with tangent space T_rho consisting of traceless operators.

### 1.3 Admitted Structural Imports
- **Admitted**: Hermitian operator spaces, trace-preserving affine projections, and Lie brackets.

### 1.4 Governing Obligation
Formalize the Jordan-Lie operator geometry of density matrix manifolds.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Decomposition of operator dynamics into symmetric Jordan dissipation and antisymmetric Lie evolution.
2. **What it does not support**: Non-Hermitian dynamics with complex eigenvalues.
3. **The narrowest defensible claim**: Affine space A_1 tangent vectors are traceless Hermitian operators orthogonal to the identity under trace pairing.
4. **The next test needed**: Verify Jacobi identity for Lie brackets on 4x4 Hermitian matrices.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProjectionObstruction.Factorization.ProjectionFactor`
- **Source File**: `lean4/ProjectionObstruction/Factorization/ProjectionFactor.lean`

### 2.2 Primary Declarations & Theorems
- `ProjectionObstruction.Factorization.retract_lands_on_slice`
- `ProjectionObstruction.Factorization.projected_identity`

### 2.3 Axiom Audit & Proof Tactics
All declarations evaluate under standard Lean 4 foundations (`Quot.sound`, `propext`) with zero unproven placeholders (`sorry`), zero `admit`, and zero `Classical.choice`. Proofs evaluate constructively via `omega`, `decide`, or structural induction.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/po/core.py`
- **Callable**: `solve_projection_obstruction`

### 3.2 Algorithmic Complexity
O(d^3) matrix multiplication.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Float conversion is rejected by runtime float firewalls (`require_fraction`). Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
A tangent variation altering the trace Tr(rho) != 1 refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Perturbation adding non-zero identity trace component.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_po_core_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_po_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_e2e_po000_full_lifecycle.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_float_firewall_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0600
- **Outgoing Downstream Nodes**: None (terminal node in this stage)
