---
id: "TFQ-0451"
code: "PGW-NO-ENDOGENOUS-DEMAND-GENERATOR"
title: "no-endogenous-demand-generator"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "d2dfaec3-d3a3-59e1-ba78-27c8c6ba1ff4"
parents:
  - "TFQ-0450"
children:
  - "TFQ-0452"
  - "TFQ-0453"
  - "TFQ-0454"
ledger_rows:
  - "GEN-CH07-D01"
lean_module: "WitnessedDifference.WdpBatch7"
lean_theorems:
  - "WitnessedDifference.WdpBatch7.allPairsCount"
  - "WitnessedDifference.WdpBatch7.closure_round_bound_allPairs"
  - "WitnessedDifference.WdpBatch7.closure_fixpoint_no_unresolved_demand"
python_oracle: "code/python/src/wdp/genesis_and_sn.py"
test_tiers:
  unit: "code/python/tests/unit/test_genesis_and_sn_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0451] no-endogenous-demand-generator

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `d2dfaec3-d3a3-59e1-ba78-27c8c6ba1ff4`  
> **Parent Derivation(s)**: TFQ-0450  
> **Lean 4 Correspondence**: `WitnessedDifference.WdpBatch7` (`lean4/WitnessedDifference/WdpBatch7.lean`)  
> **Python Mechanization**: `code/python/src/wdp/genesis_and_sn.py` (`all_pairs_count`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Demand accounting on finite presentation sets terminates at a fixpoint with no endogenous demand generation.

### 1.2 Formal Mathematical Statement
On $n$ presentations, the number of distinct unordered demand pairs is bounded by $\binom{n}{2} = n(n-1)/2$. Each resolution round discharges at least one pair. In at most $n(n-1)/2$ rounds, the system reaches a fixpoint with zero unresolved demand: $S_{\mathrm{next}} = \emptyset$. No fresh demand can be generated endogenously without external supply.

### 1.3 Admitted Structural Imports
- **Admitted**: Finite presentation carrier sets and pairwise demand registers.

### 1.4 Governing Obligation
Establish finite bound $n(n-1)/2$ on total demand and demonstrate termination at zero unresolved demand.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Definite termination of pairwise demand resolution within $n(n-1)/2$ rounds.
2. **What it does not support**: Infinite demand loops or spontaneous demand generation in closed systems.
3. **The narrowest defensible claim**: All-pairs demand is bounded by $n(n-1)/2$ and terminates at a zero-demand fixpoint.
4. **The next test needed**: Run demand discharge simulations across $n \in \{2, 3, 4, 5, 10\}$.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch7`
- **Source File**: `lean4/WitnessedDifference/WdpBatch7.lean`
- **Replay Receipt**: `lean4/WitnessedDifference/WdpBatch7Rep.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.WdpBatch7.allPairsCount`
- `WitnessedDifference.WdpBatch7.closure_round_bound_allPairs`
- `WitnessedDifference.WdpBatch7.closure_fixpoint_no_unresolved_demand`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.WdpBatch7` compile cleanly under standard classical foundations without unresolved obligations (`sorry`). Tactics rely on exact arithmetic, decision procedures (`decide`, `omega`), and structural induction over finite complexes.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/genesis_and_sn.py`
- **Function**: `all_pairs_count`

### 3.2 Algorithmic Complexity
Demand step tracking in $O(n^2)$ integer operations.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Generating fresh demand without external input after reaching fixpoint refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Asserting unresolved demand $> 0$ after $n(n-1)/2$ rounds of complete discharge fails closed.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_genesis_and_sn_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0450
- **Outgoing Downstream Nodes**: TFQ-0452, TFQ-0453, TFQ-0454
