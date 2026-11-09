---
id: "TFQ-0593"
code: "PGW-WDP-SPATIAL-CURVED-COMPLEX"
title: "wdp-ch16-spatial-curved-complex-retraction"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "fcd66b9a-d10d-5710-aaf7-bac2ab5537ba"
parents:
  - "TFQ-0592"
children:
  - "TFQ-0594"
ledger_rows:
  - "WDP-CH16-P01"
lean_module: "WitnessedDifference.Descent"
lean_theorems:
  - "WitnessedDifference.Descent.function_descends_iff_fiber_constant"
  - "WitnessedDifference.Descent.obstruction_empty_iff_factors"
python_oracle: "code/python/src/wdp/chapters/ch16_spatial_curvature.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_12_to_17_unit.py"
  integration: "code/python/tests/integration/test_canonical_chapters_lean_receipt_parity.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_chapter_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0593] wdp-ch16-spatial-curved-complex-retraction

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `fcd66b9a-d10d-5710-aaf7-bac2ab5537ba`  
> **Parent Derivation(s)**: TFQ-0592  
> **Lean 4 Correspondence**: `WitnessedDifference.Descent` (`lean4/WitnessedDifference/Descent.lean`)  
> **Python Mechanization**: `code/python/src/wdp/chapters/ch16_spatial_curvature.py` (`evaluate_ch16`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
A target function on states descends to presentations if and only if it is constant on every presentation fiber.

### 1.2 Formal Mathematical Statement
Let $q : X \to P$ and $F : X \to Y$. The obstruction set is $\mathrm{Obs}(F, q) = \{(x, y) \in X \times X : q(x) = q(y) \wedge F(x) \ne F(y)\}$. There exists a factor $\bar{F} : P \to Y$ with $\bar{F} \circ q = F$ if and only if $\mathrm{Obs}(F, q) = \emptyset$.

### 1.3 Admitted Structural Imports
- **Admitted**: Finite relation products and fiber constancy testing.

### 1.4 Governing Obligation
Characterize function descent via explicit obstruction set computation.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Fiber constancy theorem and normalized chain contraction identities.
2. **What it does not support**: Smooth curvature tensors or continuous connection forms.
3. **The narrowest defensible claim**: Function $F$ descends through $q$ if and only if the obstruction set is empty.
4. **The next test needed**: Evaluating chain contraction homotopy identities $1 - ir = dh + hd$ on cube complexes.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.Descent`
- **Source File**: `lean4/WitnessedDifference/Descent.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.Descent.function_descends_iff_fiber_constant`
- `WitnessedDifference.Descent.obstruction_empty_iff_factors`

### 2.3 Axiom Audit & Proof Tactics
All theorems compile cleanly under standard foundations (`propext`, `Quot.sound`, `Classical.choice`) with zero unproven placeholders (`sorry`). Proof tactics rely on constructive case analysis, discrete arithmetic (`omega`, `decide`), and induction over finite carriers.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/chapters/ch16_spatial_curvature.py`
- **Function**: `evaluate_ch16`

### 3.2 Algorithmic Complexity
Time $O(|X|^2)$ pairwise comparison; Space $O(|X|)$ fiber mapping.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Factoring a function with a non-empty obstruction set refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Injecting fiber-varying values asserting obstruction set detection.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_canonical_chapters_12_to_17_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_canonical_chapters_lean_receipt_parity.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_chapter_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0592
- **Outgoing Downstream Nodes**: TFQ-0594
