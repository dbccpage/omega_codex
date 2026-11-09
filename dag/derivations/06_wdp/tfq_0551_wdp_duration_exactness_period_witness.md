---
id: "TFQ-0551"
code: "PGW-WDP-DURATION-EXACTNESS-PERIOD-WITNESS"
title: "wdp-duration-exactness-period-witness"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "15dfcca5-03d7-5e92-8e37-3d03d8729d14"
parents:
  - "TFQ-0550"
children:
  - "TFQ-0552"
ledger_rows:
  - "WDP-CH07-P01"
lean_module: "WitnessedDifference.Succession"
lean_theorems:
  - "WitnessedDifference.FinitePath.duration_append"
  - "WitnessedDifference.FinitePath.exact_duration_path_independent"
python_oracle: "code/python/src/wdp/chapters/ch07_duration_clocks.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_06_to_11_unit.py"
  integration: "code/python/tests/integration/test_canonical_chapters_lean_receipt_parity.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_chapter_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0551] wdp-duration-exactness-period-witness

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `15dfcca5-03d7-5e92-8e37-3d03d8729d14`  
> **Parent Derivation(s)**: TFQ-0550  
> **Lean 4 Correspondence**: `WitnessedDifference.History` (`lean4/WitnessedDifference/History.lean`)  
> **Python Mechanization**: `code/python/src/wdp/chapters/ch07_duration_clocks.py` (`evaluate_ch07`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Path duration accumulates additively along step chains and becomes path-independent when the 1-cochain is exact.

### 1.2 Formal Mathematical Statement
For a path $p = (e_1, \dots, e_k)$ and edge durations $\tau : E \to \mathbb{Q}_{\ge 0}$, the duration is $\mathrm{Dur}(p) = \sum_{i=1}^k \tau(e_i)$. If $\tau = d_0 t$ is a coboundary, $\mathrm{Dur}(p) = t(\mathrm{end}) - t(\mathrm{start})$, independent of the intermediate trajectory.

### 1.3 Admitted Structural Imports
- **Admitted**: Finite path algebras and exact rational edge valuations.

### 1.4 Governing Obligation
Distinguish between path-dependent durations and exact potential-driven clock times.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Path additivity and conservative path independence for exact duration cochains.
2. **What it does not support**: Relativistic proper time in continuous pseudo-Riemannian spacetimes.
3. **The narrowest defensible claim**: When $	au = d_0 t$, path duration depends only on initial and final vertices.
4. **The next test needed**: Evaluating duration error accumulation along non-exact clock cycles.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.Succession`
- **Source File**: `lean4/WitnessedDifference/Succession.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.FinitePath.duration_append`
- `WitnessedDifference.FinitePath.exact_duration_path_independent`

### 2.3 Axiom Audit & Proof Tactics
All theorems compile cleanly under standard foundations (`propext`, `Quot.sound`, `Classical.choice`) with zero unproven placeholders (`sorry`). Proof tactics rely on constructive case analysis, discrete arithmetic (`omega`, `decide`), and induction over finite carriers.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/chapters/ch07_duration_clocks.py`
- **Function**: `evaluate_ch07`

### 3.2 Algorithmic Complexity
Time $O(|p|)$ to sum path duration; Space $O(1)$ rational accumulator.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Finding two paths with the same endpoints having different durations under an exact cochain refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Testing closed loop on non-exact cochain asserting non-zero accumulated duration.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_canonical_chapters_06_to_11_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_canonical_chapters_lean_receipt_parity.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_chapter_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0550
- **Outgoing Downstream Nodes**: TFQ-0552
