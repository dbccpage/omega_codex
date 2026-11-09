---
id: "TFQ-0580"
code: "PGW-WDP-EXACT-SCALAR-HADAMARD-OBSTRUCTION"
title: "wdp-exact-scalar-hadamard-obstruction"
stage: "06_wdp"
status: "PROVED_LEAN"
uuid: "feaa8f14-5f20-5365-b9cf-aa00f6efd4eb"
parents:
  - "TFQ-0579"
children:
  - "TFQ-1026"
ledger_rows:
  - "WDP-CH03-Q02"
lean_module: "WitnessedDifference.WdpBatch4"
lean_theorems:
  - "WitnessedDifference.WdpBatch4.nat_two_mul_sq_ne_sq"
  - "WitnessedDifference.WdpBatch4.int_two_mul_sq_ne_sq"
  - "WitnessedDifference.WdpBatch4.exact_scalar_hadamard_and_t_obstruction"
python_oracle: "code/python/src/wdp/quantum_foundations.py"
test_tiers:
  unit: "code/python/tests/unit/test_quantum_foundations_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0580] wdp-exact-scalar-hadamard-obstruction

> **Stage**: `06_wdp` | **Status**: `PROVED_LEAN`  
> **UUID**: `feaa8f14-5f20-5365-b9cf-aa00f6efd4eb`  
> **Parent Derivation(s)**: TFQ-0579  
> **Lean 4 Correspondence**: `WitnessedDifference.WdpBatch4` (`lean4/WitnessedDifference/WdpBatch4.lean`)  
> **Python Mechanization**: `code/python/src/wdp/quantum_foundations.py` (`verify_2adic_hadamard_obstruction`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Standard unitary gates like Hadamard require quadratic scalar extensions that are obstructed over exact rational numbers.

### 1.2 Formal Mathematical Statement
By 2-adic valuation descent, the Diophantine equation $2 a^2 = b^2$ has no nonzero integer solutions $a, b \in \mathbb{Z} \setminus \{0\}$. Consequently, $\sqrt{2} \notin \mathbb{Q}$, which obstructs the real symmetric Hadamard matrix $H = \frac{1}{\sqrt{2}}\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$ and $T = \mathrm{diag}(1, e^{i\pi/4})$ from unitarity over exact rational scalars $\mathbb{Q}$ without adjoining algebraic irrationals.

### 1.3 Admitted Structural Imports
- **Admitted**: Integer 2-adic valuation and field of rational numbers $\mathbb{Q}$.

### 1.4 Governing Obligation
Establish $2 a^2 
e b^2$ for nonzero integers and characterize the rational scalar Hadamard obstruction.

### 1.5 Claim Hygiene Scope
1. **What it supports**: The non-existence of rational square roots of 2 and algebraic obstruction to rational Hadamard unitarity.
2. **What it does not support**: Obstruction of Hadamard matrices in algebraic extensions like $\mathbb{Q}(\sqrt{2})$.
3. **The narrowest defensible claim**: Hadamard unitarity is obstructed over the base field $\mathbb{Q}$ by the irrationality of $\sqrt{2}$.
4. **The next test needed**: Evaluate pythagorean phase approximations to irrational Hadamard rotations.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch4`
- **Source File**: `lean4/WitnessedDifference/WdpBatch4.lean`
- **Replay Receipt**: `lean4/WitnessedDifference/WdpBatch4Rep.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.WdpBatch4.nat_two_mul_sq_ne_sq`
- `WitnessedDifference.WdpBatch4.int_two_mul_sq_ne_sq`
- `WitnessedDifference.WdpBatch4.exact_scalar_hadamard_and_t_obstruction`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.WdpBatch4` compile cleanly under standard classical foundations without unresolved obligations (`sorry`). Tactics rely on exact arithmetic, decision procedures (`decide`, `omega`), and structural induction over finite complexes.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/quantum_foundations.py`
- **Function**: `verify_2adic_hadamard_obstruction`

### 3.2 Algorithmic Complexity
2-adic parity descent in $O(\log(\min(|a|, |b|)))$ steps.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Finding nonzero integers $a, b$ with $2 a^2 = b^2$ refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Attempting to invert $H_{\mathbb{Q}} = egin{pmatrix} 1 & 1 \ 1 & -1 \end{pmatrix}$ with $H^T H = I_2$ fails closed.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_quantum_foundations_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0579
- **Outgoing Downstream Nodes**: TFQ-1026
