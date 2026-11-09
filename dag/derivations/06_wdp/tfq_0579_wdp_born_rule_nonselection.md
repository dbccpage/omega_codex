---
id: "TFQ-0579"
code: "PGW-WDP-BORN-RULE-NONSELECTION"
title: "wdp-born-rule-nonselection"
stage: "06_wdp"
status: "PROVED_LEAN"
uuid: "9f65d95a-13bb-573b-af27-6e985d56a639"
parents:
  - "TFQ-0575"
children:
  - "TFQ-0580"
ledger_rows:
  - "WDP-CH03-Q01"
lean_module: "WitnessedDifference.WdpBatch3"
lean_theorems:
  - "WitnessedDifference.WdpBatch3.deformed_probability_normalized"
  - "WitnessedDifference.WdpBatch3.deformed_probability_nonnegative"
  - "WitnessedDifference.WdpBatch3.born_rule_nonselection_gen_wdp_65"
python_oracle: "code/python/src/wdp/quantum_foundations.py"
test_tiers:
  unit: "code/python/tests/unit/test_quantum_foundations_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0579] wdp-born-rule-nonselection

> **Stage**: `06_wdp` | **Status**: `PROVED_LEAN`  
> **UUID**: `9f65d95a-13bb-573b-af27-6e985d56a639`  
> **Parent Derivation(s)**: TFQ-0575  
> **Lean 4 Correspondence**: `WitnessedDifference.WdpBatch3` (`lean4/WitnessedDifference/WdpBatch3.lean`)  
> **Python Mechanization**: `code/python/src/wdp/quantum_foundations.py` (`born_affine_readout`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
The standard Born quadratic rule $\mathrm{tr}(ho E)$ is not uniquely selected by probability axioms alone without contextuality or Gleason constraints.

### 1.2 Formal Mathematical Statement
The 1-parameter family of affine state-effect evaluations $p_\lambda(E) = \lambda \mathrm{tr}(\rho E) + (1-\lambda)\frac{\mathrm{tr}(E)}{2}$ preserves nonnegativity and normalization $\sum_i p_\lambda(E_i) = 1$ for all $\lambda \in [0, 1]$. At $\lambda = 1/2$, on pure state $|0\rangle\langle 0|$ and effect $E = |0\rangle\langle 0|$, $p_{1/2}(E) = 3/4 \ne 1$, demonstrating that probability normalization does not select $\lambda = 1$.

### 1.3 Admitted Structural Imports
- **Admitted**: Density matrices and positive operator valued effects over $\mathbb{Q}$.

### 1.4 Governing Obligation
Construct normalized 1-parameter probability family and exhibit non-selection of $\lambda = 1$ at $\lambda = 1/2$.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Existence of normalized, nonnegative affine probability deformations satisfying basic probability axioms.
2. **What it does not support**: A derivation of the Born rule from probability axioms alone.
3. **The narrowest defensible claim**: Probability axioms alone admit a 1-parameter family of valid readouts, leaving the standard Born rule unselected.
4. **The next test needed**: Evaluate deformed readouts under composite systems and tensor product structures.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch3`
- **Source File**: `lean4/WitnessedDifference/WdpBatch3.lean`
- **Replay Receipt**: `lean4/WitnessedDifference/WdpBatch3Rep.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.WdpBatch3.deformed_probability_normalized`
- `WitnessedDifference.WdpBatch3.deformed_probability_nonnegative`
- `WitnessedDifference.WdpBatch3.born_rule_nonselection_gen_wdp_65`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.WdpBatch3` compile cleanly under standard classical foundations without unresolved obligations (`sorry`). Tactics rely on exact arithmetic, decision procedures (`decide`, `omega`), and structural induction over finite complexes.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/quantum_foundations.py`
- **Function**: `born_affine_readout`

### 3.2 Algorithmic Complexity
Matrix trace evaluation in $O(d^3)$ with dimension $d=2$.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Finding a parameter $\lambda \in [0, 1]$ where $p_\lambda$ violates normalization or nonnegativity refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Asserting $p_{1/2}(|0angle\langle 0|) = 1$ on $|0angle$ triggers assertion failure.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_quantum_foundations_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0575
- **Outgoing Downstream Nodes**: TFQ-0580
