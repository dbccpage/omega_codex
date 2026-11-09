---
id: "TFQ-0573"
code: "PGW-WDP-OUT-3-REALIZABLE-FUTURE-OBSERVATION"
title: "wdp-out-3-realizable-future-observation"
stage: "06_wdp"
status: "PROVED_LEAN"
uuid: "ef47fc84-c860-5afe-8129-c0e53414e010"
parents:
  - "TFQ-0571"
children:
  - "TFQ-0574"
ledger_rows:
  - "WDP-CH02-O03"
lean_module: "WitnessedDifference.WdpBatch3"
lean_theorems:
  - "WitnessedDifference.WdpBatch3.obs_decoder_unique_on_nonempty"
  - "WitnessedDifference.WdpBatch3.eight_state_realizable_observation_gen_wdp_71"
python_oracle: "code/python/src/wdp/observer_completion.py"
test_tiers:
  unit: "code/python/tests/unit/test_observer_completion_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0573] wdp-out-3-realizable-future-observation

> **Stage**: `06_wdp` | **Status**: `PROVED_LEAN`  
> **UUID**: `ef47fc84-c860-5afe-8129-c0e53414e010`  
> **Parent Derivation(s)**: TFQ-0571  
> **Lean 4 Correspondence**: `WitnessedDifference.WdpBatch3` (`lean4/WitnessedDifference/WdpBatch3.lean`)  
> **Python Mechanization**: `code/python/src/wdp/observer_completion.py` (`verify_realizable_observation_8state`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Evaluating future observations from finite histories requires optimizing cost across transition graphs with state restoration.

### 1.2 Formal Mathematical Statement
On an 8-state model equipped with read, flip, and restore transitions, future observation costs under exact rational valuation satisfy the strict ordering $15/4 < 4 < 6$. Observation decoder functions are uniquely determined on non-empty fibers.

### 1.3 Admitted Structural Imports
- **Admitted**: Finite 8-state transition automaton with rational transition costs.

### 1.4 Governing Obligation
Certify exact cost bounds $15/4 < 4 < 6$ and fiber uniqueness on realizable observation tables.

### 1.5 Claim Hygiene Scope
1. **What it supports**: The exact cost hierarchy $15/4 < 4 < 6$ and unique fiber reconstruction in the 8-state automaton.
2. **What it does not support**: Extrapolation to arbitrary continuous state dynamical systems.
3. **The narrowest defensible claim**: In the declared 8-state model, optimal observation costs satisfy $15/4 < 4 < 6$.
4. **The next test needed**: Perturb transition cost matrices by rational deltas to check sensitivity of the strict ordering.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch3`
- **Source File**: `lean4/WitnessedDifference/WdpBatch3.lean`
- **Replay Receipt**: `lean4/WitnessedDifference/WdpBatch3Rep.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.WdpBatch3.obs_decoder_unique_on_nonempty`
- `WitnessedDifference.WdpBatch3.eight_state_realizable_observation_gen_wdp_71`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.WdpBatch3` compile cleanly under standard classical foundations without unresolved obligations (`sorry`). Tactics rely on exact arithmetic, decision procedures (`decide`, `omega`), and structural induction over finite complexes.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/observer_completion.py`
- **Function**: `verify_realizable_observation_8state`

### 3.2 Algorithmic Complexity
Finite state graph shortest path search in $O(|V| + |E|)$ with $|V|=8$.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Finding a realization schedule with cost less than $15/4$ in the 8-state model refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Swapping transition costs to invert the $15/4 < 4$ ordering triggers assertion failure.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_observer_completion_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0571
- **Outgoing Downstream Nodes**: TFQ-0574
