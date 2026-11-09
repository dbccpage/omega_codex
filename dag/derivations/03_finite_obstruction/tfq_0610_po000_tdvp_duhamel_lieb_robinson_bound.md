---
id: "TFQ-0610"
code: "PGW-PO-000-TDVP-DUHAMEL"
title: "po000-tdvp-duhamel-lieb-robinson-bound"
stage: "03_finite_obstruction"
status: "PROVED_LEAN"
uuid: "c91cd301-ea92-5dcd-8a34-fd305688c8df"
parents:
  - "TFQ-0600"
children:
  []
ledger_rows:
  - "PO000-T510"
lean_module: "ProjectionObstruction.CAQD.Duhamel"
lean_theorems:
  - "ProjectionObstruction.CAQD.duhamel_observable_bound"
  - "ProjectionObstruction.CAQD.single_step_holder_bound"
python_oracle: "code/python/src/po/core.py"
test_tiers:
  unit: "code/python/tests/unit/test_po_core_unit.py"
  integration: "code/python/tests/integration/test_po_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_e2e_caqd_adaptive_simulation.py"
  mutation: "code/python/tests/mutation/test_adversarial_float_firewall_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0610] po000-tdvp-duhamel-lieb-robinson-bound

> **Stage**: `03_finite_obstruction` | **Status**: `PROVED_LEAN`  
> **UUID**: `c91cd301-ea92-5dcd-8a34-fd305688c8df`  
> **Parent Derivation(s)**: TFQ-0600  
> **Lean 4 Correspondence**: `ProjectionObstruction.CAQD.Duhamel` (`lean4/ProjectionObstruction/CAQD/Duhamel.lean`)  
> **Python Mechanization**: `code/python/src/po/core.py` (`solve_exact_l1_lp`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
TDVP Duhamel observable error bound and cut-edge Pythagorean rate law.

### 1.2 Formal Mathematical Statement
Observable error under TDVP projection decomposes across cut edges with Pythagorean rate law nu_{global}^2 = sum nu_e^2.

### 1.3 Admitted Structural Imports
- **Admitted**: Lieb-Robinson bounds, Duhamel integral representation, and cut-edge decompositions.

### 1.4 Governing Obligation
Derive edge-decomposed Duhamel observable error bounds for TDVP trajectories.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Edge-wise decomposition of observable errors under projected Hamiltonian dynamics.
2. **What it does not support**: Unbounded long-range interactions violating Lieb-Robinson velocity bounds.
3. **The narrowest defensible claim**: Observable errors are bounded by the sum of cut-edge projection residuals weighted by contractive dual propagators.
4. **The next test needed**: Test Lieb-Robinson spatial decay on 1D spin chain with local couplings.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProjectionObstruction.CAQD.Duhamel`
- **Source File**: `lean4/ProjectionObstruction/CAQD/Duhamel.lean`

### 2.2 Primary Declarations & Theorems
- `ProjectionObstruction.CAQD.duhamel_observable_bound`
- `ProjectionObstruction.CAQD.single_step_holder_bound`

### 2.3 Axiom Audit & Proof Tactics
All declarations evaluate under standard Lean 4 foundations (`Quot.sound`, `propext`) with zero unproven placeholders (`sorry`), zero `admit`, and zero `Classical.choice`. Proofs evaluate constructively via `omega`, `decide`, or structural induction.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/po/core.py`
- **Callable**: `solve_exact_l1_lp`

### 3.2 Algorithmic Complexity
O(|E_cut| * T) for trajectory duration T.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Float conversion is rejected by runtime float firewalls (`require_fraction`). Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
An observable error violating the cumulative edge sum bound refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Non-local Hamiltonian with power-law tails exceeding exponential cutoffs.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_po_core_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_po_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_e2e_caqd_adaptive_simulation.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_float_firewall_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0600
- **Outgoing Downstream Nodes**: None (terminal node in this stage)
