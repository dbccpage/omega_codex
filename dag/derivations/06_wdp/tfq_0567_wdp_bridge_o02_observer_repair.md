---
id: "TFQ-0567"
code: "PGW-WDP-BRIDGE-O02-OBSERVER-REPAIR"
title: "wdp-bridge-o02-observer-repair"
stage: "06_wdp"
status: "PROVED_LEAN"
uuid: "86399574-7c99-5918-8e92-01a5be5f2b7b"
parents:
  - "TFQ-0554"
children:
  - "TFQ-0570"
ledger_rows:
  - "WDP-CH06-B02"
lean_module: "WitnessedDifference.WdpBatch6"
lean_theorems:
  - "WitnessedDifference.WdpBatch6.asymmetricStepCost_ne"
  - "WitnessedDifference.WdpBatch6.orientation_sensitive_pair_defect_nonreflection"
python_oracle: "code/python/src/wdp/witness.py"
test_tiers:
  unit: "code/python/tests/unit/test_witness_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0567] wdp-bridge-o02-observer-repair

> **Stage**: `06_wdp` | **Status**: `PROVED_LEAN`  
> **UUID**: `86399574-7c99-5918-8e92-01a5be5f2b7b`  
> **Parent Derivation(s)**: TFQ-0554  
> **Lean 4 Correspondence**: `WitnessedDifference.WdpBatch6` (`lean4/WitnessedDifference/WdpBatch6.lean`)  
> **Python Mechanization**: `code/python/src/wdp/witness.py` (`verify_witness`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Asymmetric transition step costs preclude spontaneous reflection of observation defects without physical compensation.

### 1.2 Formal Mathematical Statement
When edge transition costs are asymmetric ($c(u, v) \ne c(v, u)$), pair defects are orientation-sensitive. The defect cannot be reflected without explicit compensating physical actuation: $(c(u, v) - c(v, u) \ne 0)$.

### 1.3 Admitted Structural Imports
- **Admitted**: Directed graph with asymmetric edge cost assignments over integers.

### 1.4 Governing Obligation
Establish non-reflection of pair defects under asymmetric step costs.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Orientation-sensitivity of pair defects in asymmetric transition networks.
2. **What it does not support**: Reflection symmetry on directed graphs with non-reciprocal costs.
3. **The narrowest defensible claim**: Asymmetric transition costs prevent defect reflection without physical compensation.
4. **The next test needed**: Evaluate actuation compensation across directed cycle networks.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch6`
- **Source File**: `lean4/WitnessedDifference/WdpBatch6.lean`
- **Replay Receipt**: `lean4/WitnessedDifference/WdpBatch6Rep.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.WdpBatch6.asymmetricStepCost_ne`
- `WitnessedDifference.WdpBatch6.orientation_sensitive_pair_defect_nonreflection`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.WdpBatch6` compile cleanly under standard classical foundations without unresolved obligations (`sorry`). Tactics rely on exact arithmetic, decision procedures (`decide`, `omega`), and structural induction over finite complexes.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/witness.py`
- **Function**: `verify_witness`

### 3.2 Algorithmic Complexity
Cost subtraction in $O(1)$ integer operations.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Reflecting a defect on an asymmetric edge without work expenditure refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Asserting defect symmetry on asymmetric edge $c(u,v) 
e c(v,u)$ fails closed.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_witness_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0554
- **Outgoing Downstream Nodes**: TFQ-0570
