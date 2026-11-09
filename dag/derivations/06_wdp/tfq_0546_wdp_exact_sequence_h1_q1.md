---
id: "TFQ-0546"
code: "PGW-WDP-EXACT-SEQUENCE-H1-Q1"
title: "wdp-exact-sequence-h1-q1"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "4a6a4ef2-08bd-5b80-8552-97333289af2b"
parents:
  - "TFQ-0545"
children:
  - "TFQ-0548"
ledger_rows:
  - "WDP-CH04-P02"
lean_module: "WitnessedDifference.Obstruction"
lean_theorems:
  - "WitnessedDifference.Obstruction.kappa_exact_sequence"
python_oracle: "code/python/src/wdp/chapters/ch04_cochains_quotients.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_01_to_05_unit.py"
  integration: "code/python/tests/integration/test_canonical_chapters_lean_receipt_parity.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_chapter_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0546] wdp-exact-sequence-h1-q1

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `4a6a4ef2-08bd-5b80-8552-97333289af2b`  
> **Parent Derivation(s)**: TFQ-0545  
> **Lean 4 Correspondence**: `WitnessedDifference.Boundaries` (`lean4/WitnessedDifference/Boundaries.lean`)  
> **Python Mechanization**: `code/python/src/wdp/chapters/ch04_cochains_quotients.py` (`solve_triangle_circulation_certificate`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
The quotient space $Q^1 = C^1 / \mathrm{im}(d_0)$ fits into a short exact sequence capturing first cohomology $H^1$.

### 1.2 Formal Mathematical Statement
The sequence $0 \to H^1(C) \to Q^1 \xrightarrow{d_1} \mathrm{im}(d_1) \to 0$ is exact over $\mathbb{Q}$. When $H^1(C) = 0$, $d_1$ is injective on $Q^1$.

### 1.3 Admitted Structural Imports
- **Admitted**: Finite chain complexes over $\mathbb{Q}$ with linear quotient projections.

### 1.4 Governing Obligation
Establish exactness at $Q^1$ and relate kernel of $d_1$ to first cohomology.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Algebraic decomposition of quotient differences into harmonic cycles and active coboundaries.
2. **What it does not support**: Continuous Hodge decomposition on non-discrete manifolds.
3. **The narrowest defensible claim**: The kernel of $d_1$ on $Q^1$ is isomorphic to $H^1(C)$.
4. **The next test needed**: Dimension check on complete bipartite graphs $K_{3,3}$.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.Obstruction`
- **Source File**: `lean4/WitnessedDifference/Obstruction.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.Obstruction.kappa_exact_sequence`

### 2.3 Axiom Audit & Proof Tactics
All theorems compile cleanly under standard foundations (`propext`, `Quot.sound`, `Classical.choice`) with zero unproven placeholders (`sorry`). Proof tactics rely on constructive case analysis, discrete arithmetic (`omega`, `decide`), and induction over finite carriers.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/chapters/ch04_cochains_quotients.py`
- **Function**: `solve_triangle_circulation_certificate`

### 3.2 Algorithmic Complexity
Gaussian elimination $O(|E|^3)$ to compute cohomology basis; Space $O(|E|^2)$.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Finding a 1-cocycle in $Q^1$ outside $H^1$ refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Testing on tree complexes asserting $Q^1 \cong \mathrm{im}(d_1)$.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_canonical_chapters_01_to_05_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_canonical_chapters_lean_receipt_parity.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_chapter_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0545
- **Outgoing Downstream Nodes**: TFQ-0548
