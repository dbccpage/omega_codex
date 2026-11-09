---
id: "TFQ-0586"
code: "PGW-WDP-MERON-M5-TORIC-NOISE-REPAIR"
title: "wdp-meron-m5-toric-noise-repair"
stage: "06_wdp"
status: "PROVED_LEAN"
uuid: "349b83a3-f150-52fd-8638-4d3ca39deced"
parents:
  - "TFQ-0585"
children:
  - "TFQ-0587"
ledger_rows:
  - "WDP-CH06-M02"
lean_module: "WitnessedDifference.WdpBatch6"
lean_theorems:
  - "WitnessedDifference.WdpBatch6.toric_completion_criterion_iff"
  - "WitnessedDifference.WdpBatch6.toric_star_syndrome_sum_zero"
  - "WitnessedDifference.WdpBatch6.toric_restricted_tree_error_injective"
  - "WitnessedDifference.WdpBatch6.toric_cycle_error_in_syndrome_kernel"
python_oracle: "code/python/src/wdp/discrete_gauge_and_topology.py"
test_tiers:
  unit: "code/python/tests/unit/test_discrete_gauge_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0586] wdp-meron-m5-toric-noise-repair

> **Stage**: `06_wdp` | **Status**: `PROVED_LEAN`  
> **UUID**: `349b83a3-f150-52fd-8638-4d3ca39deced`  
> **Parent Derivation(s)**: TFQ-0585  
> **Lean 4 Correspondence**: `WitnessedDifference.WdpBatch6` (`lean4/WitnessedDifference/WdpBatch6.lean`)  
> **Python Mechanization**: `code/python/src/wdp/discrete_gauge_and_topology.py` (`toric_star_syndrome_sum`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Toric code noise repair exploits the homological separation between spanning tree errors and non-trivial cycle errors.

### 1.2 Formal Mathematical Statement
On a $2 \times 2$ toric code complex (4 vertices, 8 edges, 4 faces), star syndromes satisfy the zero-sum conservation law: $\sum_{v \in V} s_v \equiv 0 \pmod 2$. Errors restricted to spanning trees are injectively recovered from vertex syndromes. Non-trivial homological cycle errors produce zero syndrome, remaining in the syndrome kernel and defining protected logical operators.

### 1.3 Admitted Structural Imports
- **Admitted**: Toric code cell complex on $T^2$ with $\mathbb{Z}_2$ homology.

### 1.4 Governing Obligation
Establish star syndrome zero-sum law, tree error injectivity, and homological cycle kernel inclusion.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Homological noise protection: spanning tree errors are syndromes, while cycle errors are logical.
2. **What it does not support**: Correction of non-trivial cycle errors by syndrome measurements alone.
3. **The narrowest defensible claim**: Toric star syndromes sum to zero mod 2; tree errors are correctable while cycle errors lie in the syndrome kernel.
4. **The next test needed**: Evaluate syndrome decoding on higher genus Riemann surfaces.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch6`
- **Source File**: `lean4/WitnessedDifference/WdpBatch6.lean`
- **Replay Receipt**: `lean4/WitnessedDifference/WdpBatch6Rep.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.WdpBatch6.toric_completion_criterion_iff`
- `WitnessedDifference.WdpBatch6.toric_star_syndrome_sum_zero`
- `WitnessedDifference.WdpBatch6.toric_restricted_tree_error_injective`
- `WitnessedDifference.WdpBatch6.toric_cycle_error_in_syndrome_kernel`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.WdpBatch6` compile cleanly under standard classical foundations without unresolved obligations (`sorry`). Tactics rely on exact arithmetic, decision procedures (`decide`, `omega`), and structural induction over finite complexes.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/discrete_gauge_and_topology.py`
- **Function**: `toric_star_syndrome_sum`

### 3.2 Algorithmic Complexity
Binary syndrome evaluation in $O(|E|)$ operations.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Finding a valid toric state where star syndromes do not sum to 0 mod 2 refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Injecting single edge error and checking non-zero syndrome.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_discrete_gauge_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0585
- **Outgoing Downstream Nodes**: TFQ-0587
