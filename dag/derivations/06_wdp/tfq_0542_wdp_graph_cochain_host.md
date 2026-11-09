---
id: "TFQ-0542"
code: "PGW-WDP-GRAPH-COCHAIN-HOST"
title: "wdp-graph-cochain-host"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "83837bdc-fae4-5eef-ad3c-a0e355a0d5e0"
parents:
  - "TFQ-0541"
children:
  - "TFQ-0545"
ledger_rows:
  - "WDP-CH04-D01"
lean_module: "WitnessedDifference.Obstruction"
lean_theorems:
  - "WitnessedDifference.Obstruction.kappa_well_defined"
python_oracle: "code/python/src/wdp/chapters/ch04_cochains_quotients.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_01_to_05_unit.py"
  integration: "code/python/tests/integration/test_canonical_chapters_lean_receipt_parity.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_chapter_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0542] wdp-graph-cochain-host

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `83837bdc-fae4-5eef-ad3c-a0e355a0d5e0`  
> **Parent Derivation(s)**: TFQ-0541  
> **Lean 4 Correspondence**: `WitnessedDifference.Boundaries` (`lean4/WitnessedDifference/Boundaries.lean`)  
> **Python Mechanization**: `code/python/src/wdp/chapters/ch04_cochains_quotients.py` (`compute_path_discrepancy`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Finite 1-cochains host discrete difference measurements over oriented graphs with incidence boundary operators.

### 1.2 Formal Mathematical Statement
Let $G = (V, E)$ be an oriented graph. The incidence operator $d_0 : \mathbb{Q}^V \to \mathbb{Q}^E$ satisfies $(d_0 f)(u, v) = f(v) - f(u)$. For any closed path $\gamma$, $\langle \gamma, d_0 f \rangle = 0$.

### 1.3 Admitted Structural Imports
- **Admitted**: Finite oriented graphs and exact rational vector spaces.

### 1.4 Governing Obligation
Formulate 1-cochain differences without assuming smooth differential 1-forms.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Exact conservative path independence for 0-coboundaries.
2. **What it does not support**: Smooth de Rham cohomology or Riemannian metrics.
3. **The narrowest defensible claim**: Telescoping sum of $d_0 f$ around any closed edge cycle evaluates to zero.
4. **The next test needed**: Evaluating discrepancy around non-contractible cycles in multi-component graphs.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.Obstruction`
- **Source File**: `lean4/WitnessedDifference/Obstruction.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.Obstruction.kappa_well_defined`

### 2.3 Axiom Audit & Proof Tactics
All theorems compile cleanly under standard foundations (`propext`, `Quot.sound`, `Classical.choice`) with zero unproven placeholders (`sorry`). Proof tactics rely on constructive case analysis, discrete arithmetic (`omega`, `decide`), and induction over finite carriers.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/chapters/ch04_cochains_quotients.py`
- **Function**: `compute_path_discrepancy`

### 3.2 Algorithmic Complexity
Time $O(|E|)$ to evaluate coboundary; Space $O(|E|)$ cochain vector.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Finding a 0-coboundary with non-zero circulation around a closed loop refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Injecting non-exact 1-cochain asserting non-zero loop discrepancy.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_canonical_chapters_01_to_05_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_canonical_chapters_lean_receipt_parity.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_chapter_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0541
- **Outgoing Downstream Nodes**: TFQ-0545
