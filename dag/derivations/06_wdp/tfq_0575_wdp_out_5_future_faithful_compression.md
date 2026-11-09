---
id: "TFQ-0575"
code: "PGW-WDP-OUT-5-FUTURE-FAITHFUL-COMPRESSION"
title: "wdp-out-5-future-faithful-compression"
stage: "06_wdp"
status: "PROVED_LEAN"
uuid: "73e9b748-1b3a-5df1-b9b8-cb8026d4f889"
parents:
  - "TFQ-0574"
children:
  - "TFQ-0579"
ledger_rows:
  - "WDP-CH02-O05"
lean_module: "WitnessedDifference.WdpBatch3"
lean_theorems:
  - "WitnessedDifference.WdpBatch3.clippedAt_eq_self_of_sum_le"
  - "WitnessedDifference.WdpBatch3.general_horizon_clipped_signed_counts_unique"
  - "WitnessedDifference.WdpBatch3.general_horizon_sharp_collision"
python_oracle: "code/python/src/wdp/rejection_and_compression.py"
test_tiers:
  unit: "code/python/tests/unit/test_rejection_and_compression_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0575] wdp-out-5-future-faithful-compression

> **Stage**: `06_wdp` | **Status**: `PROVED_LEAN`  
> **UUID**: `73e9b748-1b3a-5df1-b9b8-cb8026d4f889`  
> **Parent Derivation(s)**: TFQ-0574  
> **Lean 4 Correspondence**: `WitnessedDifference.WdpBatch3` (`lean4/WitnessedDifference/WdpBatch3.lean`)  
> **Python Mechanization**: `code/python/src/wdp/rejection_and_compression.py` (`reconstruct_clipped_signed_counts`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Lossless history compression depth is bounded by horizon limits where clipped count statistics become non-injective.

### 1.2 Formal Mathematical Statement
For historical sequence horizon $T \le 2h$, the clipped signed count map $c_h(x) = \min(x, h)$ uniquely determines future-compatible states. At $T = 2h + 1$, an explicit sharp collision occurs: traces $(h, h+1)$ and $(h+1, h)$ yield identical clipped vectors $(h, h)$ while having different sums $2h+1$, bounding lossless compression depth.

### 1.3 Admitted Structural Imports
- **Admitted**: Discrete event sequences with signed count valuations over integers.

### 1.4 Governing Obligation
Establish uniqueness of clipped signed counts for $T \le 2h$ and construct the sharp collision at $T = 2h + 1$.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Lossless reconstruction for $T \le 2h$ and sharp collision identification at $T = 2h + 1$.
2. **What it does not support**: Lossless compression for horizons exceeding $2h$.
3. **The narrowest defensible claim**: Clipped signed counts are injective on event traces if and only if $T \le 2h$.
4. **The next test needed**: Run collision scans across varying horizon parameter $h \in \{1, 2, 3, 4, 5\}$.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch3`
- **Source File**: `lean4/WitnessedDifference/WdpBatch3.lean`
- **Replay Receipt**: `lean4/WitnessedDifference/WdpBatch3Rep.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.WdpBatch3.clippedAt_eq_self_of_sum_le`
- `WitnessedDifference.WdpBatch3.general_horizon_clipped_signed_counts_unique`
- `WitnessedDifference.WdpBatch3.general_horizon_sharp_collision`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.WdpBatch3` compile cleanly under standard classical foundations without unresolved obligations (`sorry`). Tactics rely on exact arithmetic, decision procedures (`decide`, `omega`), and structural induction over finite complexes.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/rejection_and_compression.py`
- **Function**: `reconstruct_clipped_signed_counts`

### 3.2 Algorithmic Complexity
Trace reconstruction evaluation in $O(T)$ integer operations.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Exhibiting two distinct traces with identical clipped counts at $T \le 2h$ refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Attempting trace reconstruction at $T = 2h + 1$ asserts ambiguity detection.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_rejection_and_compression_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0574
- **Outgoing Downstream Nodes**: TFQ-0579
