---
id: "TFQ-1027"
code: "FQ-IMPL-REALIFICATION-ADAPTER"
title: "fq-impl-realification-adapter"
stage: "06_wdp"
status: "COMPUTATIONAL_CONTROL"
uuid: "ede28733-9821-5833-8771-7cc0bfce6c1d"
parents:
  - "TFQ-1007"
children:
  - "TFQ-1026"
ledger_rows:
  - "FQ-CH08-R01"
lean_module: "WitnessedDifference.WdpBatch8"
lean_theorems:
  - "WitnessedDifference.WdpBatch8.realify2x2_mul_and_transpose_hom"
  - "WitnessedDifference.WdpBatch8.realify2x2_trace_and_hermitian_balance"
python_oracle: "code/python/src/wdp/genesis_and_sn.py"
test_tiers:
  unit: "code/python/tests/unit/test_genesis_and_sn_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-1027] fq-impl-realification-adapter

> **Stage**: `06_wdp` | **Status**: `COMPUTATIONAL_CONTROL`  
> **UUID**: `ede28733-9821-5833-8771-7cc0bfce6c1d`  
> **Parent Derivation(s)**: TFQ-1007  
> **Lean 4 Correspondence**: `WitnessedDifference.WdpBatch8` (`lean4/WitnessedDifference/WdpBatch8.lean`)  
> **Python Mechanization**: `code/python/src/wdp/genesis_and_sn.py` (`realify_2x2`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Complex matrix mechanics over $\mathbb{Q}(i)$ are faithfully mapped to real 4x4 matrix mechanics via the realification adapter.

### 1.2 Formal Mathematical Statement
The realification adapter $R : M_2(\mathbb{Q}(i)) \to M_4(\mathbb{Q})$ defined by $R(P + i Q) = \begin{pmatrix} P & -Q \\ Q & P \end{pmatrix}$ is an injective real algebra homomorphism: $R(A B) = R(A) R(B)$, $R(A^*) = R(A)^T$, and $\mathrm{tr}_{\mathbb{R}}(R(A)) = 2 \mathrm{Re}(\mathrm{tr}(A))$. Hermitian operators map to real symmetric matrices.

### 1.3 Admitted Structural Imports
- **Admitted**: $2 	imes 2$ matrices over $\mathbb{Q}(i)$ and $4 	imes 4$ matrices over $\mathbb{Q}$.

### 1.4 Governing Obligation
Establish multiplicative homomorphism, transpose-conjugate correspondence, and trace balance.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Faithful embedding of $2 	imes 2$ complex matrix mechanics into $4 	imes 4$ real matrix mechanics.
2. **What it does not support**: Direct complex eigenvalue readout without inverse realification projection.
3. **The narrowest defensible claim**: The adapter $R$ is an injective algebra homomorphism preserving multiplication, transpose, and Hermitian balance.
4. **The next test needed**: Verify realification preservation of matrix commutators $[A, B]$.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch8`
- **Source File**: `lean4/WitnessedDifference/WdpBatch8.lean`
- **Replay Receipt**: `lean4/WitnessedDifference/WdpBatch8Rep.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.WdpBatch8.realify2x2_mul_and_transpose_hom`
- `WitnessedDifference.WdpBatch8.realify2x2_trace_and_hermitian_balance`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.WdpBatch8` compile cleanly under standard classical foundations without unresolved obligations (`sorry`). Tactics rely on exact arithmetic, decision procedures (`decide`, `omega`), and structural induction over finite complexes.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/genesis_and_sn.py`
- **Function**: `realify_2x2`

### 3.2 Algorithmic Complexity
Matrix expansion in $O(1)$ operations.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Finding complex matrices $A, B$ where $R(A B) 
e R(A) R(B)$ refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Asserting non-Hermitian matrix maps to symmetric real matrix fails closed.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_genesis_and_sn_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-1007
- **Outgoing Downstream Nodes**: TFQ-1026
