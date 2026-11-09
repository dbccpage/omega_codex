---
id: "TFQ-0545"
code: "PGW-WDP-CLOSURE-NEEDS-DEGREE"
title: "wdp-closure-needs-degree"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "c43a77a8-f287-5fa3-b382-23e210e37763"
parents:
  - "TFQ-0542"
children:
  - "TFQ-0546"
ledger_rows:
  - "WDP-CH04-P01"
lean_module: "WitnessedDifference.Obstruction"
lean_theorems:
  - "WitnessedDifference.Obstruction.closure_charge_le_opnorm_mul_phi"
python_oracle: "code/python/src/wdp/chapters/ch04_cochains_quotients.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_01_to_05_unit.py"
  integration: "code/python/tests/integration/test_canonical_chapters_lean_receipt_parity.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_chapter_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0545] wdp-closure-needs-degree

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `c43a77a8-f287-5fa3-b382-23e210e37763`  
> **Parent Derivation(s)**: TFQ-0542  
> **Lean 4 Correspondence**: `WitnessedDifference.Boundaries` (`lean4/WitnessedDifference/Boundaries.lean`)  
> **Python Mechanization**: `code/python/src/wdp/chapters/ch04_cochains_quotients.py` (`verify_growth_monotonicity`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Detecting whether a 1-cochain difference is closed requires evaluation against 2-cells via $d_1$.

### 1.2 Formal Mathematical Statement
For cochain $\delta \in C^1$, the closure obstruction charge is $\Gamma_2(\delta) = \|d_1 \delta\|_1$. If $C^2 = \{0\}$, every 1-cochain is vacuously closed ($d_1 \delta = 0$). Hence, detecting obstruction requires non-trivial degree-2 cells.

### 1.3 Admitted Structural Imports
- **Admitted**: Two-dimensional cell complexes with oriented face boundaries.

### 1.4 Governing Obligation
Demonstrate that cycle obstruction cannot be witnessed without admitting 2-cells.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Necessity of degree-2 structure for non-vacuous closure testing.
2. **What it does not support**: Infinite-dimensional cell attachments or higher homotopy groups $\pi_n$.
3. **The narrowest defensible claim**: On complexes with $C^2 = 0$, closure obstruction $\Gamma_2$ vanishes identically.
4. **The next test needed**: Evaluation on planar graphs before and after triangle face attachment.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.Obstruction`
- **Source File**: `lean4/WitnessedDifference/Obstruction.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.Obstruction.closure_charge_le_opnorm_mul_phi`

### 2.3 Axiom Audit & Proof Tactics
All theorems compile cleanly under standard foundations (`propext`, `Quot.sound`, `Classical.choice`) with zero unproven placeholders (`sorry`). Proof tactics rely on constructive case analysis, discrete arithmetic (`omega`, `decide`), and induction over finite carriers.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/chapters/ch04_cochains_quotients.py`
- **Function**: `verify_growth_monotonicity`

### 3.2 Algorithmic Complexity
Time $O(|F| \cdot |E|)$ matrix multiplication; Space $O(|F|)$ cochain storage.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Measuring non-zero curl on a complex with no 2-cells refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Evaluating complex with 1-cell cycle asserting zero curl until 2-cell attached.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_canonical_chapters_01_to_05_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_canonical_chapters_lean_receipt_parity.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_chapter_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0542
- **Outgoing Downstream Nodes**: TFQ-0546
