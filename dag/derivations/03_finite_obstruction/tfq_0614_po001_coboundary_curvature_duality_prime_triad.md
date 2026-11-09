---
id: "TFQ-0614"
code: "PGW-PO-001-PRIME-TRIAD-DUALITY"
title: "po001-coboundary-curvature-duality-prime-triad"
stage: "03_finite_obstruction"
status: "PROVED_LEAN"
uuid: "304b3958-9bb0-5f99-98c8-f54609eada8e"
parents:
  - "TFQ-0601"
children:
  []
ledger_rows:
  - "PO001-T21"
lean_module: "ProjectionObstruction.Presheaf.PrimeTriadRouter"
lean_theorems:
  - "ProjectionObstruction.Presheaf.flat_chain_zero_curvature"
  - "ProjectionObstruction.Presheaf.early_halting_soundness"
python_oracle: "code/python/src/po/dual_certifier.py"
test_tiers:
  unit: "code/python/tests/unit/test_po_dual_certifier_unit.py"
  integration: "code/python/tests/integration/test_po_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_e2e_po001_covering_edge_workflow.py"
  mutation: "code/python/tests/mutation/test_adversarial_float_firewall_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0614] po001-coboundary-curvature-duality-prime-triad

> **Stage**: `03_finite_obstruction` | **Status**: `PROVED_LEAN`  
> **UUID**: `304b3958-9bb0-5f99-98c8-f54609eada8e`  
> **Parent Derivation(s)**: TFQ-0601  
> **Lean 4 Correspondence**: `ProjectionObstruction.Presheaf.PrimeTriadRouter` (`lean4/ProjectionObstruction/Presheaf/PrimeTriadRouter.lean`)  
> **Python Mechanization**: `code/python/src/po/dual_certifier.py` (`solve_projection_obstruction`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Coboundary-curvature duality, discrete Regge-Bianchi identity, and Prime Triad control law.

### 1.2 Formal Mathematical Statement
Curvature accumulation along chains is monotonic under extension; if a chain prefix breaches budget B, the full chain exceeds B (early halting soundness).

### 1.3 Admitted Structural Imports
- **Admitted**: Covering chains, curvature step losses, and discrete control laws.

### 1.4 Governing Obligation
Derive early halting soundness and curvature monotonicity under the Prime Triad router.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Exact early halting certificates for curvature budget violations along poset chains.
2. **What it does not support**: Continuous routing across non-discrete spaces.
3. **The narrowest defensible claim**: Accumulated curvature along chains is monotonically non-decreasing, ensuring early halting soundness.
4. **The next test needed**: Simulate chain with step loss breach and verify immediate refusal.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProjectionObstruction.Presheaf.PrimeTriadRouter`
- **Source File**: `lean4/ProjectionObstruction/Presheaf/PrimeTriadRouter.lean`

### 2.2 Primary Declarations & Theorems
- `ProjectionObstruction.Presheaf.flat_chain_zero_curvature`
- `ProjectionObstruction.Presheaf.early_halting_soundness`

### 2.3 Axiom Audit & Proof Tactics
All declarations evaluate under standard Lean 4 foundations (`Quot.sound`, `propext`) with zero unproven placeholders (`sorry`), zero `admit`, and zero `Classical.choice`. Proofs evaluate constructively via `omega`, `decide`, or structural induction.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/po/dual_certifier.py`
- **Callable**: `solve_projection_obstruction`

### 3.2 Algorithmic Complexity
O(L) chain step evaluation.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Float conversion is rejected by runtime float firewalls (`require_fraction`). Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Chain extension decreasing total accumulated curvature refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Admitting negative curvature steps in a positive budget system.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_po_dual_certifier_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_po_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_e2e_po001_covering_edge_workflow.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_float_firewall_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0601
- **Outgoing Downstream Nodes**: None (terminal node in this stage)
