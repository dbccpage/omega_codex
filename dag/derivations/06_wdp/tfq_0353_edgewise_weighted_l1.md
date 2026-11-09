---
id: "TFQ-0353"
code: "L1-GS000-EDGEWISE-L1"
title: "edgewise-weighted-l1"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "6d27377a-8ee5-593d-9afa-a06eb0261ee6"
parents:
  - "TFQ-0352"
children:
  - "TFQ-0354"
ledger_rows:
  - "L1-CH08-E01"
lean_module: "WitnessedDifference.WdpBatch8"
lean_theorems:
  - "WitnessedDifference.WdpBatch8.edgewise_weighted_l1_scaling_and_disjoint_additivity"
  - "WitnessedDifference.WdpBatch8.orbit_constant_weights_collapse_to_unweighted_l1"
  - "WitnessedDifference.WdpBatch8.gs000_counterexamples_ce1_to_ce5"
python_oracle: "code/python/src/wdp/obstruction.py"
test_tiers:
  unit: "code/python/tests/unit/test_obstruction_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0353] edgewise-weighted-l1

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `6d27377a-8ee5-593d-9afa-a06eb0261ee6`  
> **Parent Derivation(s)**: TFQ-0352  
> **Lean 4 Correspondence**: `WitnessedDifference.WdpBatch8` (`lean4/WitnessedDifference/WdpBatch8.lean`)  
> **Python Mechanization**: `code/python/src/wdp/obstruction.py` (`exact_quotient_l1`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Under admitted observer hypotheses H1 through H5, edgewise weighted L1 emerges as the unique admissible difference aggregator.

### 1.2 Formal Mathematical Statement
Under hypotheses H1–H5, the edgewise weighted $\ell^1$ norm $\|x\|_{1,w} = \sum_e w_e |x_e|$ satisfies positive scaling and disjoint additivity. When edge weights are constant on group orbits, it collapses to unweighted $\ell^1$. Counterexamples CE1 through CE5 systematically refute $\ell^2$, $\ell^\infty$, and non-additive norms.

### 1.3 Admitted Structural Imports
- **Admitted**: Observer hypotheses H1–H5 and counterexamples CE1–CE5 over rational cochains.

### 1.4 Governing Obligation
Establish scaling and additivity of edgewise L1 and verify CE1–CE5 norm refutations.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Edgewise weighted L1 norm satisfies observer hypotheses H1–H5 and refutes alternatives CE1–CE5.
2. **What it does not support**: Uniqueness of L1 when hypothesis H2 (disjoint additivity) is relaxed.
3. **The narrowest defensible claim**: Under H1–H5, edgewise weighted L1 satisfies scaling and additivity, collapsing on orbit-constant weights.
4. **The next test needed**: Evaluate counterexamples CE1–CE5 across higher-degree cochains.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch8`
- **Source File**: `lean4/WitnessedDifference/WdpBatch8.lean`
- **Replay Receipt**: `lean4/WitnessedDifference/WdpBatch8Rep.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.WdpBatch8.edgewise_weighted_l1_scaling_and_disjoint_additivity`
- `WitnessedDifference.WdpBatch8.orbit_constant_weights_collapse_to_unweighted_l1`
- `WitnessedDifference.WdpBatch8.gs000_counterexamples_ce1_to_ce5`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.WdpBatch8` compile cleanly under standard classical foundations without unresolved obligations (`sorry`). Tactics rely on exact arithmetic, decision procedures (`decide`, `omega`), and structural induction over finite complexes.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/obstruction.py`
- **Function**: `exact_quotient_l1`

### 3.2 Algorithmic Complexity
Weighted summation in $O(|E|)$ rational operations.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Finding an alternative norm satisfying H1–H5 that avoids collapsing to L1 refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Testing L2 on CE1 asserts additivity failure.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_obstruction_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0352
- **Outgoing Downstream Nodes**: TFQ-0354
