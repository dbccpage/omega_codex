---
id: "TFQ-0613"
code: "PGW-PO-000-STEINER-CUMULANTS"
title: "po000-connected-cumulants-steiner-tree-onset"
stage: "03_finite_obstruction"
status: "PROVED_LEAN"
uuid: "12072112-5bb6-5903-81d2-abf785af6696"
parents:
  - "TFQ-0600"
children:
  []
ledger_rows:
  - "PO000-S513"
lean_module: "ProjectionObstruction.Factorization.ShortTimeJets"
lean_theorems:
  - "ProjectionObstruction.Factorization.sum_of_two_equal_bounds"
  - "ProjectionObstruction.Factorization.two_site_rising"
  - "ProjectionObstruction.Factorization.connected_cumulant_steiner_onset_factor"
python_oracle: "code/python/src/po/core.py"
test_tiers:
  unit: "code/python/tests/unit/test_po_core_unit.py"
  integration: "code/python/tests/integration/test_po_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_e2e_po000_full_lifecycle.py"
  mutation: "code/python/tests/mutation/test_adversarial_float_firewall_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0613] po000-connected-cumulants-steiner-tree-onset

> **Stage**: `03_finite_obstruction` | **Status**: `PROVED_LEAN`  
> **UUID**: `12072112-5bb6-5903-81d2-abf785af6696`  
> **Parent Derivation(s)**: TFQ-0600  
> **Lean 4 Correspondence**: `ProjectionObstruction.Factorization.ShortTimeJets` (`lean4/ProjectionObstruction/Factorization/ShortTimeJets.lean`)  
> **Python Mechanization**: `code/python/src/po/core.py` (`solve_exact_l1_lp`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Short-time Taylor jet combinatorial factor for connected cumulant Steiner-tree onset (`connected_cumulant_steiner_onset_factor`).

### 1.2 Formal Mathematical Statement
For any order $L \in \mathbb{N}$ corresponding to a connected Steiner tree of size $L$, the short-time jet combinatorial factor satisfies $\mathrm{jetFactor}\ L = 2^{L+1}(L+1) L!$. Combined with the admitted cluster-expansion vanishing of disconnected commutator trees below minimal Steiner weight $\tau_G(S)$, this gives the onset coefficient at order $L = \tau_G(S)$.

### 1.3 Admitted Structural Imports
- **Admitted**: Connected cumulant cluster-expansion bridge showing that nested commutators on graph $G$ vanish below minimal Steiner tree weight $\tau_G(S)$.

### 1.4 Governing Obligation
Verify the exact combinatorial jet normalization $\mathrm{jetFactor}\ L = 2^{L+1}(L+1) L!$ for the Steiner onset order $L$.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Exact combinatorial normalization $\mathrm{jetFactor}\ L = 2^{L+1}(L+1) L!$ in `ShortTimeJets.lean` (`connected_cumulant_steiner_onset_factor`).
2. **What it does not support**: Unconditional operator-algebra cluster expansions without the admitted Steiner tree commutator bridge, or unbounded long-range interactions.
3. **The narrowest defensible claim**: In `ProjectionObstruction.Factorization.ShortTimeJets`, `connected_cumulant_steiner_onset_factor` checks `jetFactor L = 2 ^ (L + 1) * (L + 1) * factorial L`.
4. **The next test needed**: Evaluate Steiner tree onset on ladder graph with 4-point correlation.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProjectionObstruction.Factorization.ShortTimeJets`
- **Source File**: `lean4/ProjectionObstruction/Factorization/ShortTimeJets.lean`

### 2.2 Primary Declarations & Theorems
- `ProjectionObstruction.Factorization.sum_of_two_equal_bounds`
- `ProjectionObstruction.Factorization.two_site_rising`
- `ProjectionObstruction.Factorization.connected_cumulant_steiner_onset_factor`

### 2.3 Axiom Audit & Proof Tactics
All declarations evaluate under standard Lean 4 foundations (`Quot.sound`, `propext`) with zero unproven placeholders (`sorry`), zero `admit`, and zero `Classical.choice`. Proofs evaluate constructively via `omega`, `decide`, or structural induction.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/po/core.py`
- **Callable**: `solve_exact_l1_lp`

### 3.2 Algorithmic Complexity
O(2^|S| * |V|) Steiner tree approximation; O(d^{2|S|}) cumulant evaluation.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Float conversion is rejected by runtime float firewalls (`require_fraction`). Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Non-zero connected cumulant appearing at order below Steiner tree weight under the admitted cluster expansion refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Direct coupling edge added between distant sites.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_po_core_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_po_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_e2e_po000_full_lifecycle.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_float_firewall_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0600
- **Outgoing Downstream Nodes**: None (terminal node in this stage)
