---
id: "TFQ-0454"
code: "PGW-SEALED-TERMINAL-STATEMENT"
title: "sealed-terminal-statement"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "1339dd05-26d5-5bf4-92d6-00047e85a2b6"
parents:
  - "TFQ-0451"
children:
  - "TFQ-0461"
ledger_rows:
  - "GEN-CH07-T01"
lean_module: "WitnessedDifference.WdpBatch7"
lean_theorems:
  - "WitnessedDifference.WdpBatch7.sealed_terminal_clauses_a_to_f_bundle"
python_oracle: "code/python/src/wdp/genesis_and_sn.py"
test_tiers:
  unit: "code/python/tests/unit/test_genesis_and_sn_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0454] sealed-terminal-statement

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `1339dd05-26d5-5bf4-92d6-00047e85a2b6`  
> **Parent Derivation(s)**: TFQ-0451  
> **Lean 4 Correspondence**: `WitnessedDifference.WdpBatch7` (`lean4/WitnessedDifference/WdpBatch7.lean`)  
> **Python Mechanization**: `code/python/src/wdp/genesis_and_sn.py` (`DemandAccount`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Sealed terminal conditions bundle clauses governing inertia, non-spontaneous demand, and refusal boundaries.

### 1.2 Formal Mathematical Statement
The sealed terminal regime bundles clauses (a) through (f): terminal demand emptiness ($S_{\mathrm{next}} = \emptyset$), historical retention of discharged demands ($d_0^* y = 0$), non-spontaneous demand generation ($B = \emptyset$), inertia of unselected readings, observational adequacy, and refusal of ungrounded extensions.

### 1.3 Admitted Structural Imports
- **Admitted**: Demand accounts and sealed terminal status records.

### 1.4 Governing Obligation
Formally bundle and verify clauses (a) through (f) at the terminal fixpoint.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Joint satisfaction of terminal clauses (a) through (f) at Genesis fixpoint.
2. **What it does not support**: Terminal status when unresolved demand remains.
3. **The narrowest defensible claim**: The terminal state satisfies the unified bundle of clauses (a) through (f).
4. **The next test needed**: Check invariance of terminal clauses under state reindexing.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch7`
- **Source File**: `lean4/WitnessedDifference/WdpBatch7.lean`
- **Replay Receipt**: `lean4/WitnessedDifference/WdpBatch7Rep.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.WdpBatch7.sealed_terminal_clauses_a_to_f_bundle`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.WdpBatch7` compile cleanly under standard classical foundations without unresolved obligations (`sorry`). Tactics rely on exact arithmetic, decision procedures (`decide`, `omega`), and structural induction over finite complexes.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/genesis_and_sn.py`
- **Function**: `DemandAccount`

### 3.2 Algorithmic Complexity
Bundle verification in $O(1)$ clause checks.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Exhibiting an unresolved demand pair in a state declared terminal refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Simulating non-empty remaining demand asserts non-terminal state.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_genesis_and_sn_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0451
- **Outgoing Downstream Nodes**: TFQ-0461
