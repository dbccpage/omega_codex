---
id: "TFQ-0601"
code: "PGW-PO-001-COVERING-EDGE"
title: "po001-covering-edge-descent-to-functorial-presheaves"
stage: "03_finite_obstruction"
status: "PROVED_LEAN"
uuid: "08f21d1a-4b97-5593-bfbb-47282fea10c2"
parents:
  - "TFQ-0326"
children:
  - "TFQ-0602"
  - "TFQ-0614"
ledger_rows:
  - "PO001-A1"
  - "PO001-A2"
lean_module: "ProjectionObstruction.Presheaf.StrictCompletion"
lean_theorems:
  - "ProjectionObstruction.Presheaf.strict_completion_from_covering_edges"
  - "ProjectionObstruction.Presheaf.StrictCompletion.chain_law"
python_oracle: "code/python/src/po/covering_edge.py"
test_tiers:
  unit: "code/python/tests/unit/test_po_covering_edge_unit.py"
  integration: "code/python/tests/integration/test_po_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_e2e_po001_covering_edge_workflow.py"
  mutation: "code/python/tests/mutation/test_adversarial_float_firewall_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0601] po001-covering-edge-descent-to-functorial-presheaves

> **Stage**: `03_finite_obstruction` | **Status**: `PROVED_LEAN`  
> **UUID**: `08f21d1a-4b97-5593-bfbb-47282fea10c2`  
> **Parent Derivation(s)**: TFQ-0326  
> **Lean 4 Correspondence**: `ProjectionObstruction.Presheaf.StrictCompletion` (`lean4/ProjectionObstruction/Presheaf/StrictCompletion.lean`)  
> **Python Mechanization**: `code/python/src/po/covering_edge.py` (`compute_operator_cocycle_bianchi`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Finite posets, saturated chains, covering relations, and strict functorial completions.

### 1.2 Formal Mathematical Statement
Every covering-edge assignment extends to a unique strict functorial completion on saturated chains, with composition curvature cochain K satisfying delta_2 K = 0.

### 1.3 Admitted Structural Imports
- **Admitted**: Finite graded posets, covering relations, and restriction maps.

### 1.4 Governing Obligation
Establish functorial presheaf descent from covering edges and discrete Bianchi identity.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Functorial chain completion and vanishing second coboundary on curvature cochains.
2. **What it does not support**: Continuous manifold connections or infinite topological categories.
3. **The narrowest defensible claim**: Covering-edge restriction maps compose uniquely along saturated chains with exact coboundary vanishing.
4. **The next test needed**: Evaluate operator cocycle Bianchi identity across diamond posets.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProjectionObstruction.Presheaf.StrictCompletion`
- **Source File**: `lean4/ProjectionObstruction/Presheaf/StrictCompletion.lean`

### 2.2 Primary Declarations & Theorems
- `ProjectionObstruction.Presheaf.strict_completion_from_covering_edges`
- `ProjectionObstruction.Presheaf.StrictCompletion.chain_law`

### 2.3 Axiom Audit & Proof Tactics
All declarations evaluate under standard Lean 4 foundations (`Quot.sound`, `propext`) with zero unproven placeholders (`sorry`), zero `admit`, and zero `Classical.choice`. Proofs evaluate constructively via `omega`, `decide`, or structural induction.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/po/covering_edge.py`
- **Callable**: `compute_operator_cocycle_bianchi`

### 3.2 Algorithmic Complexity
O(|E_cov| * L) chain composition evaluation.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Float conversion is rejected by runtime float firewalls (`require_fraction`). Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Detecting non-zero curvature coboundary delta_2 K != 0 refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Perturbed restriction maps violating associativity of composition.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_po_covering_edge_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_po_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_e2e_po001_covering_edge_workflow.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_float_firewall_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0326
- **Outgoing Downstream Nodes**: TFQ-0602, TFQ-0614
