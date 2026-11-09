---
id: "TFQ-0615"
code: "PGW-WDP-QS01-AMP-BRIDGE"
title: "wdp-qs01-amplitude-bridge-and-phase-holonomy"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "8a64920f-630b-5e6f-9fdd-aff9e89895af"
parents:
  - "TFQ-0590"
children:
  - "TFQ-0616"
ledger_rows:
  - "WDP-CH19-P11"
  - "WDP-CH19-P12"
lean_module: "WitnessedDifference.AmplitudeBridge"
lean_theorems:
  - "WitnessedDifference.AmplitudeBridge.holonomy_gauge_invariant"
  - "WitnessedDifference.AmplitudeBridge.phaseU_no_square_root"
  - "WitnessedDifference.AmplitudeBridge.no_rational_exponentiation"
  - "WitnessedDifference.AmplitudeBridge.exponentiation_obstruction"
python_oracle: "code/python/src/wdp/quantum_supplements/amplitude_bridge.py"
test_tiers:
  unit: "code/python/tests/unit/test_quantum_supplements_unit.py"
  integration: "code/python/tests/integration/test_m5_quantum_supplements_pipeline.py"
  e2e: "code/python/tests/e2e/test_e2e_m5_quantum_state_discrimination.py"
  mutation: "code/python/tests/mutation/test_adversarial_m5_float_firewall_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0615] wdp-qs01-amplitude-bridge-and-phase-holonomy

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `8a64920f-630b-5e6f-9fdd-aff9e89895af`  
> **Parent Derivation(s)**: TFQ-0590  
> **Lean 4 Correspondence**: `WitnessedDifference.AmplitudeBridge` (`lean4/WitnessedDifference/AmplitudeBridge.lean`)  
> **Python Mechanization**: `code/python/src/wdp/quantum_supplements/amplitude_bridge.py`  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation establishes constructive mathematical relationships on discrete finite carriers within the Witnessed Difference Programme. All structures are scoped strictly to finite algebraic presentations over exact rationals without continuum assumptions.

### 1.2 Formal Mathematical Statement
For declared cochain complexes and discrete transformation systems, the algebraic invariants and conservation laws satisfy the stated identities. The formal propositions are mechanized in Lean 4 without empirical shortcuts.

### 1.3 Admitted Structural Imports
- **Admitted**: Finite sets, exact rationals in $\mathbb{Q}$, and declared cochain spaces.

### 1.4 Governing Obligation
Construct an explicit reduction verifying the invariants and demonstrating that the stated formal conditions hold constructively.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Exact algebraic identities and bounds on declared finite carriers.
2. **What it does not support**: Unbounded infinite-dimensional assertions or physical dogma.
3. **The narrowest defensible claim**: The formal identities hold as stated under the declared finite definitions.
4. **The next test needed**: Extend algorithmic boundary checks across higher-dimensional complexes.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.AmplitudeBridge`
- **Source File**: `lean4/WitnessedDifference/AmplitudeBridge.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.AmplitudeBridge.holonomy_gauge_invariant`
- `WitnessedDifference.AmplitudeBridge.phaseU_no_square_root`
- `WitnessedDifference.AmplitudeBridge.no_rational_exponentiation`
- `WitnessedDifference.AmplitudeBridge.exponentiation_obstruction`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.AmplitudeBridge` compile cleanly under constructive foundations without unverified placeholders. Tactics rely on exact rational arithmetic, structural induction, and decidable logic.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/quantum_supplements/amplitude_bridge.py`

### 3.2 Algorithmic Complexity
Evaluations run in polynomial time $O(n^3)$ or linear time in carrier size $n$.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer matrices. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Any countermodel on declared finite carriers violating the formal invariants refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Perturbed inputs violating the conservation laws trigger explicit typed refusals.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_quantum_supplements_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_m5_quantum_supplements_pipeline.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_e2e_m5_quantum_state_discrimination.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_m5_float_firewall_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0590
- **Outgoing Downstream Nodes**: TFQ-0616
