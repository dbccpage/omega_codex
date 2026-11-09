---
id: "TFQ-0595"
code: "PGW-WDP-QUANTUM-RECONSTRUCTION-AUDIT"
title: "wdp-ch18-quantum-reconstruction-classical-corner"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "85536bbe-60ac-52d0-a876-6541d7b18c9c"
parents:
  - "TFQ-0594"
children:
  - "TFQ-0596"
ledger_rows:
  - "WDP-CH18-P02"
lean_module: "WitnessedDifference.ReconstructionClassification"
lean_theorems:
  - "WitnessedDifference.ReconstructionClassification.negative_indicator_no_classical_realization"
  - "WitnessedDifference.ReconstructionClassification.signed_countermodel_positive_total"
  - "WitnessedDifference.ReconstructionClassification.factors_of_fibre_invariance"
  - "WitnessedDifference.ReconstructionClassification.fibre_invariance_of_factorization"
python_oracle: "code/python/src/wdp/chapters/ch18_quantum_audit.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py"
  integration: "code/python/tests/integration/test_canonical_chapters_lean_receipt_parity.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_chapter_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0595] wdp-ch18-quantum-reconstruction-classical-corner

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `85536bbe-60ac-52d0-a876-6541d7b18c9c`  
> **Parent Derivation(s)**: TFQ-0594  
> **Lean 4 Correspondence**: `WitnessedDifference.ReconstructionClassification` (`lean4/WitnessedDifference/ReconstructionClassification.lean`)  
> **Python Mechanization**: `code/python/src/wdp/chapters/ch18_quantum_audit.py` (`evaluate_ch18`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Reconstructing quantum mechanics as an audit of operational constraints demonstrates that reversible non-negative updates are restricted to permutations.

### 1.2 Formal Mathematical Statement
Let $T \in \mathbb{Q}_{\ge 0}^{n \times n}$ be column-stochastic with column-stochastic inverse $T^{-1} \in \mathbb{Q}_{\ge 0}^{n \times n}$. Then $T$ is a permutation matrix. Breaking out of this classical corner requires signed or complex amplitudes.

### 1.3 Admitted Structural Imports
- **Admitted**: Birkhoff-von Neumann polytope geometry and Gaussian integer matrices.

### 1.4 Governing Obligation
Audit the exact boundary where classical reversible stochastic dynamics ends and quantum phase begins.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Proof that reversible stochastic channels are permutations; census of Gaussian unitaries.
2. **What it does not support**: Derivation of continuous $U(n)$ groups without discrete Gaussian integer algebra.
3. **The narrowest defensible claim**: A column-stochastic matrix with a column-stochastic inverse is a permutation matrix.
4. **The next test needed**: Exhaustive evaluation of all $5^4 = 625$ matrices in $\mathbb{Z}[i]^{2 	imes 2}$ with entries in $\{0, \pm 1, \pm i\}$.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.ReconstructionClassification`
- **Source File**: `lean4/WitnessedDifference/ReconstructionClassification.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.ReconstructionClassification.negative_indicator_no_classical_realization`
- `WitnessedDifference.ReconstructionClassification.signed_countermodel_positive_total`
- `WitnessedDifference.ReconstructionClassification.factors_of_fibre_invariance`
- `WitnessedDifference.ReconstructionClassification.fibre_invariance_of_factorization`

### 2.3 Axiom Audit & Proof Tactics
All theorems compile cleanly under standard foundations (`propext`, `Quot.sound`, `Classical.choice`) with zero unproven placeholders (`sorry`). Proof tactics rely on constructive case analysis, discrete arithmetic (`omega`, `decide`), and induction over finite carriers.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/chapters/ch18_quantum_audit.py`
- **Function**: `evaluate_ch18`

### 3.2 Algorithmic Complexity
Time $O(n^3)$ matrix inverse check; Space $O(n^2)$ matrix representation.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Finding a non-permutation stochastic matrix with a non-negative stochastic inverse refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Passing signed shear matrix asserting preservation of column sums with negative entries.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_canonical_chapters_lean_receipt_parity.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_chapter_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0594
- **Outgoing Downstream Nodes**: TFQ-0596
