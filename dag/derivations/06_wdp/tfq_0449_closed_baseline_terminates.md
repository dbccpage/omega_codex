---
id: "TFQ-0449"
code: "PGW-CLOSED-BASELINE-TERMINATES"
title: "closed-baseline-terminates"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "7e838afc-09e9-550d-92f3-040a0cea91c5"
parents:
  - "TFQ-0383"
children:
  - "TFQ-0450"
ledger_rows:
  - "GEN-CH08-C01"
lean_module: "WitnessedDifference.WdpBatch8"
lean_theorems:
  - "WitnessedDifference.WdpBatch8.closed_baseline_reading_l_and_f_tree_census"
  - "WitnessedDifference.WdpBatch8.all_branches_terminate_iff_zero_cut_or_open"
python_oracle: "code/python/src/wdp/genesis_and_sn.py"
test_tiers:
  unit: "code/python/tests/unit/test_genesis_and_sn_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0449] closed-baseline-terminates

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `7e838afc-09e9-550d-92f3-040a0cea91c5`  
> **Parent Derivation(s)**: TFQ-0383  
> **Lean 4 Correspondence**: `WitnessedDifference.WdpBatch8` (`lean4/WitnessedDifference/WdpBatch8.lean`)  
> **Python Mechanization**: `code/python/src/wdp/genesis_and_sn.py` (`closed_baseline_tree_census`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Under closed baseline conditions, tree census of readings L and F confirms that all branches terminate in finite steps.

### 1.2 Formal Mathematical Statement
Under closed baseline conditions, tree census of readings $L_0, L_1$ and $F_0, F_1$ demonstrates that every branch terminates if and only if cuts are zero or explicitly left open. Closed processes exhibit no non-terminating branches.

### 1.3 Admitted Structural Imports
- **Admitted**: Finite decision tree models and reading functions $L$ and $F$.

### 1.4 Governing Obligation
Perform tree census of branches L and F and establish termination under closed baseline conditions.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Finite termination of all process branches under closed baseline conditions.
2. **What it does not support**: Termination of open systems with continuous external energy/information supply.
3. **The narrowest defensible claim**: All branches terminate in the closed baseline reading tree census.
4. **The next test needed**: Evaluate tree census across extended decision depth.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch8`
- **Source File**: `lean4/WitnessedDifference/WdpBatch8.lean`
- **Replay Receipt**: `lean4/WitnessedDifference/WdpBatch8Rep.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.WdpBatch8.closed_baseline_reading_l_and_f_tree_census`
- `WitnessedDifference.WdpBatch8.all_branches_terminate_iff_zero_cut_or_open`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.WdpBatch8` compile cleanly under standard classical foundations without unresolved obligations (`sorry`). Tactics rely on exact arithmetic, decision procedures (`decide`, `omega`), and structural induction over finite complexes.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/genesis_and_sn.py`
- **Function**: `closed_baseline_tree_census`

### 3.2 Algorithmic Complexity
Tree leaf enumeration in $O(|B|)$ where $|B|=4$.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Finding a non-terminating branch in the closed reading census refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Simulating open cut asserting non-termination.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_genesis_and_sn_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0383
- **Outgoing Downstream Nodes**: TFQ-0450
