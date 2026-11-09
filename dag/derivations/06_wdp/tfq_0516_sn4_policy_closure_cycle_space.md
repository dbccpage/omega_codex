---
id: "TFQ-0516"
code: "PGW-SN4-POLICY-CLOSURE-CYCLE-SPACE"
title: "sn4-policy-closure-cycle-space"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "d59a360a-630d-51f0-984b-8cd671f1f702"
parents:
  - "TFQ-0514"
children:
  - "TFQ-0522"
ledger_rows:
  - "MSSN-CH07-C01"
lean_module: "WitnessedDifference.WdpBatch7"
lean_theorems:
  - "WitnessedDifference.WdpBatch7.sn4_terminal_demand_empty_with_retained_history"
  - "WitnessedDifference.WdpBatch7.complete_graph_cycle_rank_identity"
python_oracle: "code/python/src/wdp/cochains.py"
test_tiers:
  unit: "code/python/tests/unit/test_cochains_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0516] sn4-policy-closure-cycle-space

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `d59a360a-630d-51f0-984b-8cd671f1f702`  
> **Parent Derivation(s)**: TFQ-0514  
> **Lean 4 Correspondence**: `WitnessedDifference.WdpBatch7` (`lean4/WitnessedDifference/WdpBatch7.lean`)  
> **Python Mechanization**: `code/python/src/wdp/cochains.py` (`complete_graph_cycle_rank`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
The cycle space rank of complete graphs governs the dimension of closed difference constraints in S(n) closure.

### 1.2 Formal Mathematical Statement
In the complete graph $K_n$, the 1-cycle space rank satisfies $\dim(Z_1(K_n)) = \binom{n-1}{2} = (n-1)(n-2)/2$. For $n=4$, $\dim(Z_1(K_4)) = 3$. At stage $n=4$, terminal demand is empty while retaining the complete historical cycle space.

### 1.3 Admitted Structural Imports
- **Admitted**: Complete graph $K_n$ incidence matrices and 1-cycle subspaces.

### 1.4 Governing Obligation
Establish cycle rank identity $\dim(Z_1(K_n)) = \binom{n-1}{2}$ and verify $K_4$ rank 3.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Exact cycle space dimension $(n-1)(n-2)/2$ for complete graphs.
2. **What it does not support**: Cycle space rank formula for non-complete or disconnected topologies.
3. **The narrowest defensible claim**: The cycle rank of complete graph $K_n$ is $(n-1)(n-2)/2$, equaling 3 for $K_4$.
4. **The next test needed**: Compute cycle ranks for complete graphs up to $n=10$.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch7`
- **Source File**: `lean4/WitnessedDifference/WdpBatch7.lean`
- **Replay Receipt**: `lean4/WitnessedDifference/WdpBatch7Rep.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.WdpBatch7.sn4_terminal_demand_empty_with_retained_history`
- `WitnessedDifference.WdpBatch7.complete_graph_cycle_rank_identity`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.WdpBatch7` compile cleanly under standard classical foundations without unresolved obligations (`sorry`). Tactics rely on exact arithmetic, decision procedures (`decide`, `omega`), and structural induction over finite complexes.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/cochains.py`
- **Function**: `complete_graph_cycle_rank`

### 3.2 Algorithmic Complexity
Integer combinatorics in $O(1)$ operations.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Exhibiting an independent 1-cycle in $K_4$ beyond rank 3 refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Asserting $\dim(Z_1(K_4)) = 4$ fails closed.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_cochains_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0514
- **Outgoing Downstream Nodes**: TFQ-0522
