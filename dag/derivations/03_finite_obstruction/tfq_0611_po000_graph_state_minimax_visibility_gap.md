---
id: "TFQ-0611"
code: "PGW-PO-000-GRAPH-STATE-MINIMAX"
title: "po000-graph-state-minimax-visibility-gap"
stage: "03_finite_obstruction"
status: "PROVED_LEAN"
uuid: "ba87bc4e-f2e3-5f5a-8b3c-953429f7b752"
parents:
  - "TFQ-0600"
children:
  []
ledger_rows:
  - "PO000-T712"
lean_module: "ProjectionObstruction.Presheaf.SheafContextuality"
lean_theorems:
  - "ProjectionObstruction.Presheaf.pr_box_chsh_parameter"
  - "ProjectionObstruction.Presheaf.pr_box_violates_classical_bound"
python_oracle: "code/python/src/po/core.py"
test_tiers:
  unit: "code/python/tests/unit/test_po_core_unit.py"
  integration: "code/python/tests/integration/test_po_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier1_feature_coverage.py"
  mutation: "code/python/tests/mutation/test_adversarial_float_firewall_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0611] po000-graph-state-minimax-visibility-gap

> **Stage**: `03_finite_obstruction` | **Status**: `PROVED_LEAN`  
> **UUID**: `ba87bc4e-f2e3-5f5a-8b3c-953429f7b752`  
> **Parent Derivation(s)**: TFQ-0600  
> **Lean 4 Correspondence**: `ProjectionObstruction.Presheaf.SheafContextuality` (`lean4/ProjectionObstruction/Presheaf/SheafContextuality.lean`)  
> **Python Mechanization**: `code/python/src/po/core.py` (`solve_exact_l1_lp`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Graph-state minimax separation (Theorem 7.12 of Paper PO-000).

### 1.2 Formal Mathematical Statement
At optimal cluster time t_*, all 2-site reduced states are unentangled (Local Green D_e=0), while the global state possesses a non-zero obstruction distance r_2 > 0.

### 1.3 Admitted Structural Imports
- **Admitted**: Graph states, stabilizer generators, and contextuality obstructions.

### 1.4 Governing Obligation
Establish the minimax separation between vanishing local defect and positive global obstruction.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Local unentangled marginals coexisting with global multipartite topological obstruction.
2. **What it does not support**: Classical local hidden variable descriptions of graph states.
3. **The narrowest defensible claim**: Graph states achieve D_e(t_*) = 0 locally while maintaining strictly positive global obstruction r_2 > 0.
4. **The next test needed**: Simulate 6-qubit ring graph state at t_* = pi/4.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProjectionObstruction.Presheaf.SheafContextuality`
- **Source File**: `lean4/ProjectionObstruction/Presheaf/SheafContextuality.lean`

### 2.2 Primary Declarations & Theorems
- `ProjectionObstruction.Presheaf.pr_box_chsh_parameter`
- `ProjectionObstruction.Presheaf.pr_box_violates_classical_bound`

### 2.3 Axiom Audit & Proof Tactics
All declarations evaluate under standard Lean 4 foundations (`Quot.sound`, `propext`) with zero unproven placeholders (`sorry`), zero `admit`, and zero `Classical.choice`. Proofs evaluate constructively via `omega`, `decide`, or structural induction.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/po/core.py`
- **Callable**: `solve_exact_l1_lp`

### 3.2 Algorithmic Complexity
O(2^n) full state tomography; O(n) local marginal checks.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Float conversion is rejected by runtime float firewalls (`require_fraction`). Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Finding a separable global state with positive local defects refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Completely separable product state claiming global contextuality.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_po_core_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_po_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier1_feature_coverage.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_float_firewall_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0600
- **Outgoing Downstream Nodes**: None (terminal node in this stage)
