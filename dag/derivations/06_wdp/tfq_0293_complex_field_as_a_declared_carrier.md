---
id: "TFQ-0293"
code: "L1-IMP-COMPLEX-FIELD"
title: "complex-field-as-a-declared-carrier"
stage: "06_wdp"
status: "GAP"
uuid: "df25fd2a-a9a7-58b1-880a-f11321a15b8d"
parents:
  - "TFQ-0292"
children:
  - "TFQ-0294"
  - "TFQ-1002"
  - "TFQ-1037"
ledger_rows:
  - "WDP-CH05-F01"
lean_module: "WitnessedDifference.WdpBatch5"
lean_theorems:
  - "WitnessedDifference.WdpBatch5.gaussian_int_one_plus_i_not_invertible"
  - "WitnessedDifference.WdpBatch5.gaussian_rat_one_plus_i_inverse"
  - "WitnessedDifference.WdpBatch5.skew_complex_structure_two_orientations"
python_oracle: "code/python/src/wdp/chapters/ch05_quantum_carriers.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_01_to_05_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0293] complex-field-as-a-declared-carrier

> **Stage**: `06_wdp` | **Status**: `GAP`  
> **UUID**: `df25fd2a-a9a7-58b1-880a-f11321a15b8d`  
> **Parent Derivation(s)**: TFQ-0292  
> **Lean 4 Correspondence**: `WitnessedDifference.WdpBatch5` (`lean4/WitnessedDifference/WdpBatch5.lean`)  
> **Python Mechanization**: `code/python/src/wdp/core.py` (`GaussianRational.inverse`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Admitting phase rotations requires passing from Gaussian integers to the Gaussian rational field $\mathbb{Q}(i)$.

### 1.2 Formal Mathematical Statement
The Gaussian integer ring $\mathbb{Z}[i]$ is not a field because $1+i$ has norm 2 and admits no inverse in $\mathbb{Z}[i]$. In the Gaussian rational field $\mathbb{Q}(i)$, $(1+i)^{-1} = 1/2 - (1/2)i$. On the 2D rational plane $\mathbb{Q}^2$, an orthogonal complex structure $J$ ($J^T J = I_2, J^2 = -I_2$) has trace zero and leaves exactly two conjugate orientation choices $\pm J_0 = \pm \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$.

### 1.3 Admitted Structural Imports
- **Admitted**: Gaussian integers $\mathbb{Z}[i]$ and Gaussian rational arithmetic $\mathbb{Q}(i)$.

### 1.4 Governing Obligation
Establish non-invertibility of $1+i$ in $\mathbb{Z}[i]$ and classify orthogonal complex structures on $\mathbb{Q}^2$.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Field construction of $\mathbb{Q}(i)$ and two-orientation classification of planar complex structures.
2. **What it does not support**: A continuous Lie group derivation of complex numbers without algebraic carrier declaration.
3. **The narrowest defensible claim**: $\mathbb{Z}[i]$ is not a field while $\mathbb{Q}(i)$ is; orthogonal complex structures on $\mathbb{Q}^2$ are classified by $\pm J_0$.
4. **The next test needed**: Test inverse operations across dense rational Gaussian grid.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch5`
- **Source File**: `lean4/WitnessedDifference/WdpBatch5.lean`
- **Replay Receipt**: `lean4/WitnessedDifference/WdpBatch5Rep.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.WdpBatch5.gaussian_int_one_plus_i_not_invertible`
- `WitnessedDifference.WdpBatch5.gaussian_rat_one_plus_i_inverse`
- `WitnessedDifference.WdpBatch5.skew_complex_structure_two_orientations`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.WdpBatch5` compile cleanly under standard classical foundations without unresolved obligations (`sorry`). Tactics rely on exact arithmetic, decision procedures (`decide`, `omega`), and structural induction over finite complexes.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/core.py`
- **Function**: `GaussianRational.inverse`

### 3.2 Algorithmic Complexity
Gaussian rational inversion in $O(1)$ integer multiplications.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Finding an element $z \in \mathbb{Z}[i]$ such that $(1+i) z = 1$ refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Attempting integer division of $(1+i)^{-1}$ triggers non-integrality.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_core_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0292
- **Outgoing Downstream Nodes**: TFQ-0294, TFQ-1002, TFQ-1037
