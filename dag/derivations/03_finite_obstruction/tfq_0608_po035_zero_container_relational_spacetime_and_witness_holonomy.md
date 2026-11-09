---
id: "TFQ-0608"
code: "PGW-PO-035-RELATIONAL-SPACETIME"
title: "po035-zero-container-relational-spacetime-and-witness-holonomy"
stage: "03_finite_obstruction"
status: "CONDITIONAL"
uuid: "23e24195-e018-5dbf-ace2-1a260a31091b"
parents:
  - "TFQ-0605"
children:
  []
ledger_rows:
  - "PO035-A1"
lean_module: "ProjectionObstruction.Curvature.CurvedDerivation"
lean_theorems:
  - "ProjectionObstruction.Curvature.QuadRestrictionOpCore.delta2_delta1_eq_commutator_core"
python_oracle: "code/python/src/po/relational_spacetime.py"
test_tiers:
  unit: "code/python/tests/unit/test_po_relational_spacetime_unit.py"
  integration: "code/python/tests/integration/test_po_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_e2e_relational_spacetime_curvature.py"
  mutation: "code/python/tests/mutation/test_adversarial_float_firewall_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0608] po035-zero-container-relational-spacetime-and-witness-holonomy

> **Stage**: `03_finite_obstruction` | **Status**: `CONDITIONAL`  
> **UUID**: `23e24195-e018-5dbf-ace2-1a260a31091b`  
> **Parent Derivation(s)**: TFQ-0605  
> **Lean 4 Correspondence**: `ProjectionObstruction.Curvature.CurvedDerivation` (`lean4/ProjectionObstruction/Curvature/CurvedDerivation.lean`)  
> **Python Mechanization**: `code/python/src/po/relational_spacetime.py` (`RelationalSpacetimeComplex`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Zero-container relational framework, discrete carrier comparison networks, and Regge curvature.

### 1.2 Formal Mathematical Statement
In a relational spacetime complex, curvature concentrates on codimension-2 bones, where holonomy deficit angles generate projection friction.

### 1.3 Admitted Structural Imports
- **Admitted**: Simplicial complexes, codimension-2 bones, and exact deficit angle combinatorics.

### 1.4 Governing Obligation
Formulate discrete relational spacetime and witness holonomy curvature.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Relational formulation of spacetime curvature without container coordinate embeddings.
2. **What it does not support**: Continuous Einstein field equations without discrete triangulation limits.
3. **The narrowest defensible claim**: Deficit angles around codimension-2 bones generate non-zero projection friction in discrete complexes.
4. **The next test needed**: Simulate 4D Regge bone network and verify deficit angle conservation.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProjectionObstruction.Curvature.CurvedDerivation`
- **Source File**: `lean4/ProjectionObstruction/Curvature/CurvedDerivation.lean`

### 2.2 Primary Declarations & Theorems
- `ProjectionObstruction.Curvature.QuadRestrictionOpCore.delta2_delta1_eq_commutator_core`

### 2.3 Axiom Audit & Proof Tactics
All declarations evaluate under standard Lean 4 foundations (`Quot.sound`, `propext`) with zero unproven placeholders (`sorry`), zero `admit`, and zero `Classical.choice`. Proofs evaluate constructively via `omega`, `decide`, or structural induction.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/po/relational_spacetime.py`
- **Callable**: `RelationalSpacetimeComplex`

### 3.2 Algorithmic Complexity
O(|Bones| * |Triangles_per_bone|) deficit angle evaluation.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Float conversion is rejected by runtime float firewalls (`require_fraction`). Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
A closed loop around a flat bone producing non-zero deficit angle refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Improper triangulation violating bone star closure.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_po_relational_spacetime_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_po_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_e2e_relational_spacetime_curvature.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_float_firewall_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0605
- **Outgoing Downstream Nodes**: None (terminal node in this stage)
