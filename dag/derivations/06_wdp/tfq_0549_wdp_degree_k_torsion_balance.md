---
id: "TFQ-0549"
code: "PGW-WDP-DEGREE-K-TORSION-BALANCE"
title: "wdp-degree-k-torsion-balance"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "efae4646-2dbd-5c7a-8e23-071f2c56783b"
parents:
  - "TFQ-0004"
children:
  - "TFQ-1212"
ledger_rows:
  - "WDP-CH01-P03"
lean_module: "WitnessedDifference.WdpBatch2"
lean_theorems:
  - "WitnessedDifference.WdpBatch2.tetrahedron_d2_d1_zero"
  - "WitnessedDifference.WdpBatch2.degree_k_window_exact_and_bounded"
  - "WitnessedDifference.WdpBatch2.finite_graph_divergence_sum_zero"
  - "WitnessedDifference.WdpBatch2.rp2_no_integral_repair_for_single_triangle"
python_oracle: "code/python/src/wdp/cochains.py"
test_tiers:
  unit: "code/python/tests/unit/test_cochains_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0549] wdp-degree-k-torsion-balance

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `efae4646-2dbd-5c7a-8e23-071f2c56783b`  
> **Parent Derivation(s)**: TFQ-0004  
> **Lean 4 Correspondence**: `WitnessedDifference.WdpBatch2` (`lean4/WitnessedDifference/WdpBatch2.lean`)  
> **Python Mechanization**: `code/python/src/wdp/cochains.py` (`check_nilpotence_d2_d1`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Higher-degree difference operators enforce combinatorial conservation laws and expose non-orientable topological torsion obstructions.

### 1.2 Formal Mathematical Statement
On standard oriented 3-simplices, the composition of 2-cell coboundary $d_1$ and 3-cell coboundary $d_2$ vanishes identically: $d_2 \circ d_1 = 0$. For any finite graph, divergence sums to zero: $\sum_{v \in V} (d_0^* x)(v) = 0$. On the 6-vertex triangulation of $\mathbb{R}P^2$, a single elementary triangle cocycle admits a rational repair with $\Phi_1 = 1/2$, but has integral repair floor $\Phi_1^{\mathbb{Z}} \ge 1$, exhibiting a 2-torsion obstruction.

### 1.3 Admitted Structural Imports
- **Admitted**: Simplicial complex boundary matrices with oriented integer incidence coefficients.

### 1.4 Governing Obligation
Verify $d_2 \circ d_1 = 0$ on tetrahedra, divergence conservation on finite graphs, and 2-torsion gap on $\mathbb{R}P^2$.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Simplicial nilpotence at degree 2, exact divergence cancellation, and rational half-integer repair on 2-torsion cycles.
2. **What it does not support**: Integral repair of $\mathbb{R}P^2$ torsion cycles at cost less than 1.
3. **The narrowest defensible claim**: Degree-2 nilpotence holds algebraically and $\mathbb{R}P^2$ exhibits a strict half-integer vs integer repair gap.
4. **The next test needed**: Evaluate divergence conservation and torsion bounds under edge orientation sign flips.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch2`
- **Source File**: `lean4/WitnessedDifference/WdpBatch2.lean`
- **Replay Receipt**: `lean4/WitnessedDifference/WdpBatch2Rep.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.WdpBatch2.tetrahedron_d2_d1_zero`
- `WitnessedDifference.WdpBatch2.degree_k_window_exact_and_bounded`
- `WitnessedDifference.WdpBatch2.finite_graph_divergence_sum_zero`
- `WitnessedDifference.WdpBatch2.rp2_no_integral_repair_for_single_triangle`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.WdpBatch2` compile cleanly under standard classical foundations without unresolved obligations (`sorry`). Tactics rely on exact arithmetic, decision procedures (`decide`, `omega`), and structural induction over finite complexes.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/cochains.py`
- **Function**: `check_nilpotence_d2_d1`

### 3.2 Algorithmic Complexity
Matrix multiplication $O(|F| \cdot |E| \cdot |V|)$ over sparse simplicial complexes.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Finding a 3-simplex where $d_2 \circ d_1 
e 0$ or an integral repair of $\mathbb{R}P^2$ generator with cost $1/2$ refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Corrupting orientation sign in boundary matrix asserts $d_2 \circ d_1 
e 0$ detection.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_cochains_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0004
- **Outgoing Downstream Nodes**: TFQ-1212
