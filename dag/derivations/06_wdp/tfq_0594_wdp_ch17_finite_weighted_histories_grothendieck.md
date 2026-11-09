---
id: "TFQ-0594"
code: "PGW-WDP-FINITE-WEIGHTED-HISTORIES"
title: "wdp-ch17-finite-weighted-histories-grothendieck"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "f934d2a5-7b1a-5e48-a0d6-b8cc63d257eb"
parents:
  - "TFQ-0593"
children:
  - "TFQ-0595"
ledger_rows:
  - "WDP-CH17-P01"
lean_module: "WitnessedDifference.SemiringCoarseGraining"
lean_theorems:
  - "WitnessedDifference.SemiringCoarseGraining.powers_intertwine"
  - "WitnessedDifference.SemiringCoarseGraining.all_lengths_iff_length_one"
python_oracle: "code/python/src/wdp/chapters/ch17_weighted_histories.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_12_to_17_unit.py"
  integration: "code/python/tests/integration/test_canonical_chapters_lean_receipt_parity.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_chapter_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0594] wdp-ch17-finite-weighted-histories-grothendieck

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `f934d2a5-7b1a-5e48-a0d6-b8cc63d257eb`  
> **Parent Derivation(s)**: TFQ-0593  
> **Lean 4 Correspondence**: `WitnessedDifference.SemiringCoarseGraining` (`lean4/WitnessedDifference/SemiringCoarseGraining.lean`)  
> **Python Mechanization**: `code/python/src/wdp/chapters/ch17_weighted_histories.py` (`evaluate_ch17`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Weighted histories accumulate transition weights over a semiring. Non-negative rational weights form a zero-sum-free semiring.

### 1.2 Formal Mathematical Statement
For transition matrix $M \in \mathbb{Q}_{\ge 0}^{S \times S}$, the weight of path length $n$ between states $a$ and $b$ is $[M^n]_{a, b}$. The non-negative rationals satisfy $\sum w_i = 0 \iff \forall i, w_i = 0$. Coarse-graining by partition $H$ is valid if and only if Dynkin lumpability $M H = H B$ holds.

### 1.3 Admitted Structural Imports
- **Admitted**: Matrix semirings over $\mathbb{Q}_{\ge 0}$ and Dynkin lumpability criteria.

### 1.4 Governing Obligation
Establish history summation over zero-sum-free semirings before introducing signed amplitudes.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Path matrix powers, zero-sum-free cancellation laws, and exact lumpability criteria.
2. **What it does not support**: Feynman path integrals over continuum function spaces.
3. **The narrowest defensible claim**: On $\mathbb{Q}_{\ge 0}$, $\sum w_i = 0$ forces every term to vanish, preventing destructive interference.
4. **The next test needed**: Dynkin lumpability evaluation on 4-state Markov chains partitioned into 2 blocks.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.SemiringCoarseGraining`
- **Source File**: `lean4/WitnessedDifference/SemiringCoarseGraining.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.SemiringCoarseGraining.powers_intertwine`
- `WitnessedDifference.SemiringCoarseGraining.all_lengths_iff_length_one`

### 2.3 Axiom Audit & Proof Tactics
All theorems compile cleanly under standard foundations (`propext`, `Quot.sound`, `Classical.choice`) with zero unproven placeholders (`sorry`). Proof tactics rely on constructive case analysis, discrete arithmetic (`omega`, `decide`), and induction over finite carriers.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/chapters/ch17_weighted_histories.py`
- **Function**: `evaluate_ch17`

### 3.2 Algorithmic Complexity
Time $O(n |S|^3)$ matrix multiplication; Space $O(|S|^2)$ matrix buffer.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Finding non-zero non-negative rationals that sum to zero refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Testing non-lumpable partition asserting failure of $M H = H B$.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_canonical_chapters_12_to_17_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_canonical_chapters_lean_receipt_parity.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_chapter_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0593
- **Outgoing Downstream Nodes**: TFQ-0595
