---
id: "TFQ-0540"
code: "PGW-WDP-ASYMMETRY-INJECTION-LEDGER"
title: "wdp-asymmetry-injection-ledger"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "e062b03f-acd7-56c6-99c0-f546bcb9abc1"
parents:
  - "TFQ-0539"
children:
  - "TFQ-0541"
ledger_rows:
  - "WDP-CH03-P01"
lean_module: "WitnessedDifference.Symmetry"
lean_theorems:
  - "WitnessedDifference.Symmetry.no_fully_invariant_point"
  - "WitnessedDifference.Symmetry.invariant_point_forces_all_equal"
python_oracle: "code/python/src/wdp/chapters/ch03_symmetry_retention.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_01_to_05_unit.py"
  integration: "code/python/tests/integration/test_canonical_chapters_lean_receipt_parity.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_chapter_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0540] wdp-asymmetry-injection-ledger

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `e062b03f-acd7-56c6-99c0-f546bcb9abc1`  
> **Parent Derivation(s)**: TFQ-0539  
> **Lean 4 Correspondence**: `WitnessedDifference.Symmetry` (`lean4/WitnessedDifference/Symmetry.lean`)  
> **Python Mechanization**: `code/python/src/wdp/chapters/ch03_symmetry_retention.py` (`evaluate_ch03`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
When a symmetric group acts transitively on a finite carrier of size at least 2, selecting a distinguished element requires asymmetric input.

### 1.2 Formal Mathematical Statement
Let $G = \mathrm{Sym}(X)$ act on finite set $X$ with $|X| \ge 2$. The fixed-point set $X^G = \{x \in X : \forall g \in G, g(x) = x\}$ is empty. Consequently, no equivariant map $1 \to X$ exists without breaking symmetry.

### 1.3 Admitted Structural Imports
- **Admitted**: Permutation groups on finite discrete sets.

### 1.4 Governing Obligation
Account for every symmetry-breaking selection as an explicit external asymmetry cost.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Impossibility of choice-free equivariant element selection under symmetric group action.
2. **What it does not support**: Spontaneous symmetry breaking mechanisms or continuous Lie group vacuums.
3. **The narrowest defensible claim**: For $|X| \ge 2$, the fixed-point set under full permutation action is empty.
4. **The next test needed**: Evaluation under alternating group subgroups and cyclic group restrictions.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.Symmetry`
- **Source File**: `lean4/WitnessedDifference/Symmetry.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.Symmetry.no_fully_invariant_point`
- `WitnessedDifference.Symmetry.invariant_point_forces_all_equal`

### 2.3 Axiom Audit & Proof Tactics
All theorems compile cleanly under standard foundations (`propext`, `Quot.sound`, `Classical.choice`) with zero unproven placeholders (`sorry`). Proof tactics rely on constructive case analysis, discrete arithmetic (`omega`, `decide`), and induction over finite carriers.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/chapters/ch03_symmetry_retention.py`
- **Function**: `evaluate_ch03`

### 3.2 Algorithmic Complexity
Time $O(|X| \cdot |G|)$ to evaluate fixed points; Space $O(|X|)$ storage.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Finding a fixed point of $\mathrm{Sym}(X)$ for $|X| \ge 2$ refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Testing identity group action asserting $X^G = X$.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_canonical_chapters_01_to_05_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_canonical_chapters_lean_receipt_parity.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_chapter_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0539
- **Outgoing Downstream Nodes**: TFQ-0541
