---
id: "TFQ-0548"
code: "PGW-WDP-FILLED-TRIANGLE"
title: "wdp-filled-triangle"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "38fc9b45-ab2a-5ad0-a960-041d06596531"
parents:
  - "TFQ-0546"
children:
  - "TFQ-0550"
ledger_rows:
  - "WDP-CH04-P08"
lean_module: "WitnessedDifference.Obstruction"
lean_theorems:
  - "WitnessedDifference.Obstruction.filled_triangle_signature"
  - "WitnessedDifference.Obstruction.dual_certificate_lower_bound"
python_oracle: "code/python/src/wdp/chapters/ch04_cochains_quotients.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_01_to_05_unit.py"
  integration: "code/python/tests/integration/test_canonical_chapters_lean_receipt_parity.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_chapter_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0548] wdp-filled-triangle

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `38fc9b45-ab2a-5ad0-a960-041d06596531`  
> **Parent Derivation(s)**: TFQ-0546  
> **Lean 4 Correspondence**: `WitnessedDifference.Obstruction` (`lean4/WitnessedDifference/Obstruction.lean`)  
> **Python Mechanization**: `code/python/src/wdp/chapters/ch04_cochains_quotients.py` (`solve_triangle_circulation_certificate`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
On a single filled triangle $K_3$ with unit edge weights, evaluating a cochain $\delta = (1, 1, 0)$ produces an exact rational dual certificate.

### 1.2 Formal Mathematical Statement
On $K_3$ with face $f = (0, 1, 2)$ and cochain $\delta = (1, 1, 0)$, the primal $L_1$ quotient norm is $\Phi_1 = 2$, witnessed by dual circulation $y = (1, 1, -1)$ satisfying $d_0^* y = 0$ and $\|y\|_\infty \le 1$. The closure obstruction is $\Gamma_2 = 2$.

### 1.3 Admitted Structural Imports
- **Admitted**: Linear programming duality over $\mathbb{Q}$ and finite simplicial complexes.

### 1.4 Governing Obligation
Produce exact rational dual witness achieving zero duality gap.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Constructive dual certification of optimal quotient repair cost on $K_3$.
2. **What it does not support**: Non-convex optimization bounds or floating-point LP relaxations.
3. **The narrowest defensible claim**: On $K_3$ with $\delta = (1, 1, 0)$, $\Phi_1 = 2$ and dual witness $y = (1, 1, -1)$ certifies optimality.
4. **The next test needed**: Dual certification on tetrahedron with 4 faces.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.Obstruction`
- **Source File**: `lean4/WitnessedDifference/Obstruction.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.Obstruction.filled_triangle_signature`
- `WitnessedDifference.Obstruction.dual_certificate_lower_bound`

### 2.3 Axiom Audit & Proof Tactics
All theorems compile cleanly under standard foundations (`propext`, `Quot.sound`, `Classical.choice`) with zero unproven placeholders (`sorry`). Proof tactics rely on constructive case analysis, discrete arithmetic (`omega`, `decide`), and induction over finite carriers.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/chapters/ch04_cochains_quotients.py`
- **Function**: `solve_triangle_circulation_certificate`

### 3.2 Algorithmic Complexity
Simplex LP over $\mathbb{Q}$ in $O(1)$ operations on 3 edges; Space $O(1)$.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Finding a 0-cochain $f$ with $\|\delta - d_0 f\|_1 < 2$ refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Perturbing dual vector $y$ to break $d_0^* y = 0$ asserts immediate validator refusal.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_canonical_chapters_01_to_05_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_canonical_chapters_lean_receipt_parity.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_chapter_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0546
- **Outgoing Downstream Nodes**: TFQ-0550
