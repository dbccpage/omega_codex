---
id: "TFQ-0574"
code: "PGW-WDP-OUT-4-REJECTION-RULE-REUSE"
title: "wdp-out-4-rejection-rule-reuse"
stage: "06_wdp"
status: "PROVED_LEAN"
uuid: "73f577f7-8e45-5bc1-86f3-d97bb42aa7a2"
parents:
  - "TFQ-0573"
children:
  - "TFQ-0575"
  - "TFQ-0570"
ledger_rows:
  - "WDP-CH02-O04"
lean_module: "WitnessedDifference.WdpBatch3"
lean_theorems:
  - "WitnessedDifference.WdpBatch3.reuse_decode_encode2"
  - "WitnessedDifference.WdpBatch3.reuse_soundness_iff"
  - "WitnessedDifference.WdpBatch3.reuse_coverage_iff"
  - "WitnessedDifference.WdpBatch3.reuse_scan_thresholds_and_task2_trap"
python_oracle: "code/python/src/wdp/rejection_and_compression.py"
test_tiers:
  unit: "code/python/tests/unit/test_rejection_and_compression_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0574] wdp-out-4-rejection-rule-reuse

> **Stage**: `06_wdp` | **Status**: `PROVED_LEAN`  
> **UUID**: `73f577f7-8e45-5bc1-86f3-d97bb42aa7a2`  
> **Parent Derivation(s)**: TFQ-0573  
> **Lean 4 Correspondence**: `WitnessedDifference.WdpBatch3` (`lean4/WitnessedDifference/WdpBatch3.lean`)  
> **Python Mechanization**: `code/python/src/wdp/rejection_and_compression.py` (`evaluate_rejection_rule_reuse`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Rejection rules learned under one computational task can be reused only when representation transport preserves acceptance boundaries.

### 1.2 Formal Mathematical Statement
Let $T_1, T_2$ be finite decision tasks on carrier sets. A rejection filter $R_1$ transfers soundly to $T_2$ if and only if $\mathrm{im}(\tau) \subseteq \mathrm{Accept}(T_2)$ where $\tau$ is the representation transport map. When task distributions change, naive rule reuse encounters a task-change trap resulting in false acceptances.

### 1.3 Admitted Structural Imports
- **Admitted**: 9-element finite carrier set and explicit boolean acceptance filters.

### 1.4 Governing Obligation
State exact coverage condition for filter reuse and characterize the task-change trap.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Necessary and sufficient coverage criteria for filter transfer across finite discrete domains.
2. **What it does not support**: Unbounded generalization or domain adaptation behavior under unmodeled shifts.
3. **The narrowest defensible claim**: Filter reuse is sound if and only if transport image is covered by target acceptance filter.
4. **The next test needed**: Evaluate filter reuse across random permutations of 9-element carrier sets.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch3`
- **Source File**: `lean4/WitnessedDifference/WdpBatch3.lean`
- **Replay Receipt**: `lean4/WitnessedDifference/WdpBatch3Rep.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.WdpBatch3.reuse_decode_encode2`
- `WitnessedDifference.WdpBatch3.reuse_soundness_iff`
- `WitnessedDifference.WdpBatch3.reuse_coverage_iff`
- `WitnessedDifference.WdpBatch3.reuse_scan_thresholds_and_task2_trap`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.WdpBatch3` compile cleanly under standard classical foundations without unresolved obligations (`sorry`). Tactics rely on exact arithmetic, decision procedures (`decide`, `omega`), and structural induction over finite complexes.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/rejection_and_compression.py`
- **Function**: `evaluate_rejection_rule_reuse`

### 3.2 Algorithmic Complexity
Carrier set evaluation in $O(|C|)$ with $|C|=9$.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Demonstrating sound transfer when transport image violates target acceptance filter refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Applying Task 1 filter to Task 2 under unaligned distribution triggers task-change trap.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_rejection_and_compression_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0573
- **Outgoing Downstream Nodes**: TFQ-0575, TFQ-0570
