---
id: "TFQ-0552"
code: "PGW-WDP-FINITE-VALUATIONS"
title: "wdp-finite-valuations"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "47087444-272c-50a6-b069-9cca348019d7"
parents:
  - "TFQ-0551"
children:
  - "TFQ-0553"
ledger_rows:
  - "WDP-CH08-P01"
lean_module: "WitnessedDifference.Probability"
lean_theorems:
  - "WitnessedDifference.Probability.normalizedMultiplicity_nonnegative"
  - "WitnessedDifference.Probability.sum_normalizedMultiplicity"
python_oracle: "code/python/src/wdp/chapters/ch08_multiplicity_weight.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_06_to_11_unit.py"
  integration: "code/python/tests/integration/test_canonical_chapters_lean_receipt_parity.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_chapter_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0552] wdp-finite-valuations

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `47087444-272c-50a6-b069-9cca348019d7`  
> **Parent Derivation(s)**: TFQ-0551  
> **Lean 4 Correspondence**: `WitnessedDifference.Probability` (`lean4/WitnessedDifference/Probability.lean`)  
> **Python Mechanization**: `code/python/src/wdp/chapters/ch08_multiplicity_weight.py` (`evaluate_ch08`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Finite probability measures arise constructively by normalizing non-negative multiplicities over discrete atoms.

### 1.2 Formal Mathematical Statement
Let $\mu : X \to \mathbb{Q}_{\ge 0}$ be a non-trivial finite weight assignment. The normalized probability $p(x) = \mu(x) / \sum_{y \in X} \mu(y)$ satisfies $p(x) \ge 0$ and $\sum p(x) = 1$. The choice of $L_1$ vs $L_2^2$ normalization is a declared structural choice not forced by probability axioms alone.

### 1.3 Admitted Structural Imports
- **Admitted**: Finite atom sets and exact non-negative rational weights.

### 1.4 Governing Obligation
Scope finite probability to normalized counting and fence off unearned derivations of the Born rule.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Exact additive normalization and pushforward measure preservation.
2. **What it does not support**: Derivation of Born $L_2^2$ rule without quantum phase structure.
3. **The narrowest defensible claim**: Normalized multiplicities sum to 1 over any non-empty finite set with positive total mass.
4. **The next test needed**: Evaluating $L_1$ vs $L_2^2$ probability distributions on amplitude vectors $(1, 2)$.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.Probability`
- **Source File**: `lean4/WitnessedDifference/Probability.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.Probability.normalizedMultiplicity_nonnegative`
- `WitnessedDifference.Probability.sum_normalizedMultiplicity`

### 2.3 Axiom Audit & Proof Tactics
All theorems compile cleanly under standard foundations (`propext`, `Quot.sound`, `Classical.choice`) with zero unproven placeholders (`sorry`). Proof tactics rely on constructive case analysis, discrete arithmetic (`omega`, `decide`), and induction over finite carriers.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/chapters/ch08_multiplicity_weight.py`
- **Function**: `evaluate_ch08`

### 3.2 Algorithmic Complexity
Time $O(|X|)$ rational sum and division; Space $O(|X|)$ distribution array.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Finding a normalized finite distribution whose sum differs from 1 refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Attempting normalization on all-zero weight vector asserts fail-closed refusal.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_canonical_chapters_06_to_11_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_canonical_chapters_lean_receipt_parity.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_chapter_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0551
- **Outgoing Downstream Nodes**: TFQ-0553
