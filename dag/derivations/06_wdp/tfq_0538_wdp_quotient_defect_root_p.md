---
id: "TFQ-0538"
code: "PGW-WDP-QUOTIENT-DEFECT-ROOT-P"
title: "wdp-quotient-defect-root-p"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "880d7ad8-af13-55eb-b1d2-a2173f6b1a46"
parents:
  - "TFQ-0537"
children:
  - "TFQ-0539"
ledger_rows:
  - "WDP-CH02-D01"
lean_module: "WitnessedDifference.Difference"
lean_theorems:
  - "WitnessedDifference.PrimitiveDifference.parity_left"
  - "WitnessedDifference.PrimitiveDifference.parity_right"
python_oracle: "code/python/src/wdp/chapters/ch01_admitted_cut.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_01_to_05_unit.py"
  integration: "code/python/tests/integration/test_canonical_chapters_lean_receipt_parity.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_chapter_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0538] wdp-quotient-defect-root-p

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `880d7ad8-af13-55eb-b1d2-a2173f6b1a46`  
> **Parent Derivation(s)**: TFQ-0537  
> **Lean 4 Correspondence**: `WitnessedDifference.Difference` (`lean4/WitnessedDifference/Difference.lean`)  
> **Python Mechanization**: `code/python/src/wdp/chapters/ch01_admitted_cut.py` (`check_pointed_relation_predicates`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
When evaluating presentation quotients, the defect between observed presentation classes and underlying states defines a discrete residue.

### 1.2 Formal Mathematical Statement
Let $q : X \to P$ be a presentation quotient map. The quotient defect $\mathrm{Def}(q)$ is the non-negative integer $|X| - |q(X)|$. When $\mathrm{Def}(q) = 0$, $q$ is injective on $X$.

### 1.3 Admitted Structural Imports
- **Admitted**: Finite carrier sets with decidable equality and finite quotient projections.

### 1.4 Governing Obligation
Quantify quotient defect as a non-negative discrete invariant without continuous topological descent.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Exact integer counting of presentation fibers and kernel defect.
2. **What it does not support**: Smooth fiber bundles or differential geometric connections.
3. **The narrowest defensible claim**: The quotient defect vanishes if and only if the presentation projection is injective on the finite carrier.
4. **The next test needed**: Multi-stage quotient composition defect additivity tests.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.Difference`
- **Source File**: `lean4/WitnessedDifference/Difference.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.PrimitiveDifference.parity_left`
- `WitnessedDifference.PrimitiveDifference.parity_right`

### 2.3 Axiom Audit & Proof Tactics
All theorems compile cleanly under standard foundations (`propext`, `Quot.sound`, `Classical.choice`) with zero unproven placeholders (`sorry`). Proof tactics rely on constructive case analysis, discrete arithmetic (`omega`, `decide`), and induction over finite carriers.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/chapters/ch01_admitted_cut.py`
- **Function**: `check_pointed_relation_predicates`

### 3.2 Algorithmic Complexity
Time $O(|X|)$ using hash sets; Space $O(|P|)$ image storage.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Finding an injective map with non-zero quotient defect refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Testing constant map on multi-element carrier asserting maximum defect $|X| - 1$.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_canonical_chapters_01_to_05_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_canonical_chapters_lean_receipt_parity.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_chapter_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0537
- **Outgoing Downstream Nodes**: TFQ-0539
