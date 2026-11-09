---
id: "TFQ-0547"
code: "PGW-WDP-TRICHOTOMY-BOUNDS"
title: "wdp-trichotomy-bounds"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "45decd49-4235-54ad-ad92-42e148b8f311"
parents:
  - "TFQ-0546"
children:
  - "TFQ-0557"
ledger_rows:
  - "WDP-CH01-P02"
lean_module: "WitnessedDifference.WdpBatch2"
lean_theorems:
  - "WitnessedDifference.WdpBatch2.diagnostic_trichotomy_exclusive_exhaustive"
  - "WitnessedDifference.WdpBatch2.no_reverse_bound_when_h1_nontrivial"
  - "WitnessedDifference.WdpBatch2.gamma2_quotient_norm_laws"
python_oracle: "code/python/src/wdp/obstruction.py"
test_tiers:
  unit: "code/python/tests/unit/test_obstruction_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0547] wdp-trichotomy-bounds

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `45decd49-4235-54ad-ad92-42e148b8f311`  
> **Parent Derivation(s)**: TFQ-0546  
> **Lean 4 Correspondence**: `WitnessedDifference.WdpBatch2` (`lean4/WitnessedDifference/WdpBatch2.lean`)  
> **Python Mechanization**: `code/python/src/wdp/obstruction.py` (`classify_signature`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
On a degree-1 cochain window, cochain difference classes are evaluated through primal L1 quotient repair cost Phi1 and coboundary obstruction charge Gamma2.

### 1.2 Formal Mathematical Statement
Let $(C^0, C^1, C^2, d_0, d_1)$ be a finite complex with $d_1 \circ d_0 = 0$. For any cochain class $[\delta] \in Q^1 = C^1 / \mathrm{im}(d_0)$, let $\Phi_1([\delta]) = \inf_{f \in C^0} \|\delta - d_0 f\|_1$ and $\Gamma_2([\delta]) = \|d_1 \delta\|_1$. The pair $(\Phi_1, \Gamma_2)$ partitions $Q^1$ into three disjoint classes: ExactClass ($\Phi_1 = 0, \Gamma_2 = 0$), ClosedResidual ($\Phi_1 > 0, \Gamma_2 = 0$), and ActiveClosureFailure ($\Phi_1 > 0, \Gamma_2 > 0$). The fourth quadrant $\Phi_1 = 0 \wedge \Gamma_2 > 0$ is empty.

### 1.3 Admitted Structural Imports
- **Admitted**: Finite cochain complex $(C^0, C^1, C^2, d_0, d_1)$ over $\mathbb{Q}$ with nilpotence $d_1 \circ d_0 = 0$.

### 1.4 Governing Obligation
Maintain exact tripartite partition of quotient cochain signatures and forbid reverse bound $\Gamma_2 \ge c \Phi_1$ when harmonic cycles exist.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Mutual exclusivity and exhaustiveness of the three diagnostic classes over exact rational cochains.
2. **What it does not support**: A reverse bound $\Gamma_2 \ge c \Phi_1$ when first homology $H^1(C) 
e 0$.
3. **The narrowest defensible claim**: Every cochain signature $(\Phi_1, \Gamma_2)$ falls into exactly one of three diagnostic categories.
4. **The next test needed**: Simplex LP dual certification of quotient signatures across cycle graphs and complete complexes.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch2`
- **Source File**: `lean4/WitnessedDifference/WdpBatch2.lean`
- **Replay Receipt**: `lean4/WitnessedDifference/WdpBatch2Rep.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.WdpBatch2.diagnostic_trichotomy_exclusive_exhaustive`
- `WitnessedDifference.WdpBatch2.no_reverse_bound_when_h1_nontrivial`
- `WitnessedDifference.WdpBatch2.gamma2_quotient_norm_laws`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.WdpBatch2` compile cleanly under standard classical foundations without unresolved obligations (`sorry`). Tactics rely on exact arithmetic, decision procedures (`decide`, `omega`), and structural induction over finite complexes.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/obstruction.py`
- **Function**: `classify_signature`

### 3.2 Algorithmic Complexity
Time $O(|E|)$ to evaluate norm classifications given LP certificates; Space $O(|E|)$ cochain storage.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Constructing an exact coboundary $\delta = d_0 f$ with non-zero curl $d_1 \delta 
e 0$ refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Injecting synthetic signature with $\Phi_1 = 0, \Gamma_2 > 0$ asserts classification rejection.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_obstruction_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0546
- **Outgoing Downstream Nodes**: TFQ-0557
