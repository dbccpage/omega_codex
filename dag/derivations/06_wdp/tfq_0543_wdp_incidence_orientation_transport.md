---
id: "TFQ-0543"
code: "PGW-WDP-INCIDENCE-ORIENTATION-TRANSPORT"
title: "wdp-incidence-orientation-transport"
stage: "06_wdp"
status: "OPEN_OBLIGATION"
uuid: "f37c8c13-16b2-5692-94eb-e7cc41619357"
parents:
  - "TFQ-0542"
children:
  - "TFQ-0555"
ledger_rows:
  - "WDP-CH05-G01"
lean_module: "WitnessedDifference.WdpBatch5"
lean_theorems:
  - "WitnessedDifference.WdpBatch5.perm_intertwines_d0"
  - "WitnessedDifference.WdpBatch5.perm_intertwines_d1"
  - "WitnessedDifference.WdpBatch5.edge_sign_transport_preserves_d1_d0_zero"
  - "WitnessedDifference.WdpBatch5.edge_sign_transport_preserves_l1_residual"
python_oracle: "code/python/src/wdp/discrete_gauge_and_topology.py"
test_tiers:
  unit: "code/python/tests/unit/test_discrete_gauge_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0543] wdp-incidence-orientation-transport

> **Stage**: `06_wdp` | **Status**: `OPEN_OBLIGATION`  
> **UUID**: `f37c8c13-16b2-5692-94eb-e7cc41619357`  
> **Parent Derivation(s)**: TFQ-0542  
> **Lean 4 Correspondence**: `WitnessedDifference.WdpBatch5` (`lean4/WitnessedDifference/WdpBatch5.lean`)  
> **Python Mechanization**: `code/python/src/wdp/discrete_gauge_and_topology.py` (`edge_sign_gauge_transport`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Discrete gauge transport reorients edges via sign transformations while preserving coboundary nilpotence and L1 quotient costs.

### 1.2 Formal Mathematical Statement
Let $D_\sigma$ be an edge-sign diagonal gauge transformation with $\sigma_e \in \{-1, +1\}$. Coordinate permutation and gauge transport intertwine with boundary operators: $d_0^\sigma = D_\sigma d_0$ and $d_1^\sigma = d_1 D_\sigma$. Transport preserves simplicial nilpotence $d_1^\sigma \circ d_0^\sigma = 0$ and preserves exact L1 quotient residuals: $\|\delta - d_0 f\|_1 = \|D_\sigma \delta - d_0^\sigma f\|_1$.

### 1.3 Admitted Structural Imports
- **Admitted**: Simplicial complexes and edge-sign gauge group $(\mathbb{Z}_2)^{|E|}$.

### 1.4 Governing Obligation
Establish intertwining relations for edge-sign transport and invariance of L1 quotient residuals.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Exact gauge covariance of simplicial coboundaries and quotient L1 repair seminorms under sign transport.
2. **What it does not support**: Gauge covariance under non-isometric or real continuous transformations.
3. **The narrowest defensible claim**: Edge-sign gauge transformations intertwine with coboundaries and preserve quotient L1 residuals identically.
4. **The next test needed**: Apply randomized sign gauge transformations to complex and evaluate certificate invariance.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch5`
- **Source File**: `lean4/WitnessedDifference/WdpBatch5.lean`
- **Replay Receipt**: `lean4/WitnessedDifference/WdpBatch5Rep.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.WdpBatch5.perm_intertwines_d0`
- `WitnessedDifference.WdpBatch5.perm_intertwines_d1`
- `WitnessedDifference.WdpBatch5.edge_sign_transport_preserves_d1_d0_zero`
- `WitnessedDifference.WdpBatch5.edge_sign_transport_preserves_l1_residual`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.WdpBatch5` compile cleanly under standard classical foundations without unresolved obligations (`sorry`). Tactics rely on exact arithmetic, decision procedures (`decide`, `omega`), and structural induction over finite complexes.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/discrete_gauge_and_topology.py`
- **Function**: `edge_sign_gauge_transport`

### 3.2 Algorithmic Complexity
Diagonal matrix sign multiplication in $O(|E|)$ operations.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Finding a sign assignment where $d_1^\sigma \circ d_0^\sigma 
e 0$ or residual norm changes refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Injecting inconsistent sign transform to vertices breaks nilpotence.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_discrete_gauge_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0542
- **Outgoing Downstream Nodes**: TFQ-0555
