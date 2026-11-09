---
id: "TFQ-0632"
code: "PGW-WDP-GB07-ROOT-GAUGE"
title: "wdp-gb07-root-gauge-normalization-gradient-shift"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "c13f2889-7712-5a8d-9548-e2afb46f90eb"
parents:
  - "TFQ-0631"
children:
  - "TFQ-0633"
ledger_rows:
  - "GEN-WDP-11"
  - "GEN-WDP-12"
lean_module: "WitnessedDifference.RootGaugeNormalization"
lean_theorems:
  - "WitnessedDifference.RootGaugeNormalization.potential_at_root"
  - "WitnessedDifference.RootGaugeNormalization.normal_after_shift"
python_oracle: "code/python/src/wdp/genesis_bridges/root_gauge.py"
test_tiers:
  unit: "code/python/tests/unit/test_quantum_supplements_unit.py"
  integration: "code/python/tests/integration/test_m5_quantum_supplements_pipeline.py"
  e2e: "code/python/tests/e2e/test_e2e_m5_quantum_state_discrimination.py"
  mutation: "code/python/tests/mutation/test_adversarial_m5_float_firewall_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0632] wdp-gb07-root-gauge-normalization-gradient-shift

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `c13f2889-7712-5a8d-9548-e2afb46f90eb`  
> **Parent Derivation(s)**: TFQ-0631  
> **Lean 4 Correspondence**: `WitnessedDifference.RootGaugeNormalization` (`lean4/WitnessedDifference/RootGaugeNormalization.lean`)  
> **Python Mechanization**: `code/python/src/wdp/genesis_bridges/root_gauge.py`  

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
- **Module**: `WitnessedDifference.RootGaugeNormalization`
- **Source File**: `lean4/WitnessedDifference/RootGaugeNormalization.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.RootGaugeNormalization.potential_at_root`
- `WitnessedDifference.RootGaugeNormalization.normal_after_shift`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.RootGaugeNormalization` compile cleanly under constructive foundations without unverified placeholders. Tactics rely on exact rational arithmetic, structural induction, and decidable logic.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/genesis_bridges/root_gauge.py`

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
- **Incoming Parent Nodes**: TFQ-0631
- **Outgoing Downstream Nodes**: TFQ-0633
