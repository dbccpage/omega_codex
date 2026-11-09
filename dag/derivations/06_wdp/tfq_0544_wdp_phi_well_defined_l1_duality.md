---
id: "TFQ-0544"
code: "PGW-WDP-PHI-WELL-DEFINED-L1-DUALITY"
title: "wdp-phi-well-defined-l1-duality"
stage: "06_wdp"
status: "CONDITIONAL"
uuid: "e9c07c57-ad2e-591b-9c5f-34c327144059"
parents:
  - "TFQ-0542"
children:
  - "TFQ-0556"
ledger_rows:
  - "WDP-CH04-L01"
lean_module: "WitnessedDifference.WdpBatch4"
lean_theorems:
  - "WitnessedDifference.WdpBatch4.weighted_residual_shift_invariant"
  - "WitnessedDifference.WdpBatch4.dual_pairing_coboundary_invariant"
  - "WitnessedDifference.WdpBatch4.weighted_l1_weak_duality_triangle"
  - "WitnessedDifference.WdpBatch4.certified_primal_dual_optimality"
python_oracle: "code/python/src/wdp/obstruction.py"
test_tiers:
  unit: "code/python/tests/unit/test_obstruction_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0544] wdp-phi-well-defined-l1-duality

> **Stage**: `06_wdp` | **Status**: `CONDITIONAL`  
> **UUID**: `e9c07c57-ad2e-591b-9c5f-34c327144059`  
> **Parent Derivation(s)**: TFQ-0542  
> **Lean 4 Correspondence**: `WitnessedDifference.WdpBatch4` (`lean4/WitnessedDifference/WdpBatch4.lean`)  
> **Python Mechanization**: `code/python/src/wdp/obstruction.py` (`exact_quotient_l1`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
The quotient repair seminorm Phi1 is well-defined on equivalence classes and certified through exact linear programming duality.

### 1.2 Formal Mathematical Statement
For weighted finite complex with positive weights $w \in \mathbb{Q}_{>0}^{|E|}$, the quotient repair cost $\Phi_{1,w}([\delta]) = \inf_{f \in C^0} \|\delta - d_0 f\|_{1,w}$ is shift-invariant: $\Phi_{1,w}([\delta + d_0 g]) = \Phi_{1,w}([\delta])$. By strong LP duality, $\Phi_{1,w}([\delta]) = \max \{ \langle y, \delta \rangle : d_0^* y = 0, |y_e| \le w_e \}$, establishing zero duality gap with exact rational dual circulation witness $y$.

### 1.3 Admitted Structural Imports
- **Admitted**: Finite simplicial complex with positive rational edge weights $w > 0$.

### 1.4 Governing Obligation
Establish shift invariance and certified zero duality gap for weighted quotient L1 repair.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Shift-invariance and exact primal-dual certification of the weighted L1 quotient seminorm.
2. **What it does not support**: Duality certification over infinite complexes or non-rational weights.
3. **The narrowest defensible claim**: The quotient L1 seminorm is well-defined on equivalence classes and equals the optimal circulation dual value.
4. **The next test needed**: Solve two-phase simplex LP across dense graphs and verify duality gap is identically zero.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch4`
- **Source File**: `lean4/WitnessedDifference/WdpBatch4.lean`
- **Replay Receipt**: `lean4/WitnessedDifference/WdpBatch4Rep.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.WdpBatch4.weighted_residual_shift_invariant`
- `WitnessedDifference.WdpBatch4.dual_pairing_coboundary_invariant`
- `WitnessedDifference.WdpBatch4.weighted_l1_weak_duality_triangle`
- `WitnessedDifference.WdpBatch4.certified_primal_dual_optimality`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.WdpBatch4` compile cleanly under standard classical foundations without unresolved obligations (`sorry`). Tactics rely on exact arithmetic, decision procedures (`decide`, `omega`), and structural induction over finite complexes.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/obstruction.py`
- **Function**: `exact_quotient_l1`

### 3.2 Algorithmic Complexity
Two-phase simplex LP over exact rationals with worst-case exponential, polynomial average.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Finding a representative shift that alters $\Phi_1$ or a dual circulation violating $|y_e| \le w_e$ refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Perturbing dual potential by non-zero divergence asserts certificate rejection.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_obstruction_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0542
- **Outgoing Downstream Nodes**: TFQ-0556
