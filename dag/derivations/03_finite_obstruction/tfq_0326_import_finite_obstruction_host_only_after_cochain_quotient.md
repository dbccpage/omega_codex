---
id: "TFQ-0326"
code: "PGW-FO-HOST-COCHAIN-QUOTIENT"
title: "import-finite-obstruction-host-only-after-cochain-quotient"
stage: "03_finite_obstruction"
status: "SOURCE_RECORD"
uuid: "077a51cc-ff72-5531-b181-94dd41cde988"
parents:
  - "TFQ-0325"
children:
  - "TFQ-0600"
  - "TFQ-0601"
ledger_rows:
  - "FO-S000-09"
lean_module: "ProjectionObstruction.DualWitness.WeakDuality"
lean_theorems:
  - "ProjectionObstruction.DualWitness.weak_duality_bound"
  - "ProjectionObstruction.DualWitness.duality_gap_nonnegative"
python_oracle: "code/python/src/po/simplicial.py"
test_tiers:
  unit: "code/python/tests/unit/test_po_simplicial_unit.py"
  integration: "code/python/tests/integration/test_cross_language_parity.py"
  e2e: "code/python/tests/e2e/test_e2e_po000_full_lifecycle.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0326] import-finite-obstruction-host-only-after-cochain-quotient

> **Stage**: `03_finite_obstruction` | **Status**: `SOURCE_RECORD`  
> **UUID**: `077a51cc-ff72-5531-b181-94dd41cde988`  
> **Parent Derivation(s)**: TFQ-0325  
> **Lean 4 Correspondence**: `ProjectionObstruction.DualWitness.WeakDuality` (`lean4/ProjectionObstruction/DualWitness/WeakDuality.lean`)  
> **Python Mechanization**: `code/python/src/po/simplicial.py` (`SimplicialComplex`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Constructing the 2-truncated cochain host C^0 -> C^1 -> C^2 and quotient space Q^1.

### 1.2 Formal Mathematical Statement
The quotient space Q^1 = C^1 / im(d_0) inherits an exact seminorm Phi_1([H]) = min_T ||H - d_0 T||_{1,w} satisfying weak duality.

### 1.3 Admitted Structural Imports
- **Admitted**: Simplicial complexes, coboundary matrices, and quotient linear algebra.

### 1.4 Governing Obligation
Admit finite obstruction host structures only after the cochain quotient is established.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Well-defined quotient seminorms on truncated simplicial cochain complexes.
2. **What it does not support**: Continuous cohomology theories or infinite simplicial complexes.
3. **The narrowest defensible claim**: The 2-truncated cochain complex quotient Q^1 is well-defined and admits exact dual LP certification.
4. **The next test needed**: Compute coboundary matrix nilpotence d_1 d_0 = 0 across arbitrary complexes.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProjectionObstruction.DualWitness.WeakDuality`
- **Source File**: `lean4/ProjectionObstruction/DualWitness/WeakDuality.lean`

### 2.2 Primary Declarations & Theorems
- `ProjectionObstruction.DualWitness.weak_duality_bound`
- `ProjectionObstruction.DualWitness.duality_gap_nonnegative`

### 2.3 Axiom Audit & Proof Tactics
All declarations evaluate under standard Lean 4 foundations (`Quot.sound`, `propext`) with zero unproven placeholders (`sorry`), zero `admit`, and zero `Classical.choice`. Proofs evaluate constructively via `omega`, `decide`, or structural induction.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/po/simplicial.py`
- **Callable**: `SimplicialComplex`

### 3.2 Algorithmic Complexity
O(|V| * |E| + |E| * |F|) matrix product.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Float conversion is rejected by runtime float firewalls (`require_fraction`). Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Non-zero product d_1 d_0 != 0 refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Perturbing vertex incidence orientations violating complex nilpotence.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_po_simplicial_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_cross_language_parity.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_e2e_po000_full_lifecycle.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0325
- **Outgoing Downstream Nodes**: TFQ-0600, TFQ-0601
