---
id: "TFQ-0651"
code: "PGW-WDP-SC04-CERTIFIED-PRESERVERS"
title: "wdp-sc04-certified-preservers-unit-norm-phase"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "1a981b8f-3ef3-598a-a289-765fa01cf3a9"
parents:
  - "TFQ-0650"
children:
  - "TFQ-0652"
ledger_rows:
  - "WDP-R12-P01"
  - "WDP-R12-P02"
lean_module: "WitnessedDifference.CertifiedPreservers"
lean_theorems:
  - "WitnessedDifference.CertifiedPreservers.form_positive"
  - "WitnessedDifference.CertifiedPreservers.form_smul_self"
python_oracle: "code/python/src/wdp/standalone_calculi/certified_preservers.py"
test_tiers:
  unit: "code/python/tests/unit/test_quantum_supplements_unit.py"
  integration: "code/python/tests/integration/test_m5_quantum_supplements_pipeline.py"
  e2e: "code/python/tests/e2e/test_e2e_m5_quantum_state_discrimination.py"
  mutation: "code/python/tests/mutation/test_adversarial_m5_float_firewall_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0651] wdp-sc04-certified-preservers-unit-norm-phase

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `1a981b8f-3ef3-598a-a289-765fa01cf3a9`  
> **Parent Derivation(s)**: TFQ-0650  
> **Lean 4 Correspondence**: `WitnessedDifference.CertifiedPreservers` (`lean4/WitnessedDifference/CertifiedPreservers.lean`)  
> **Python Mechanization**: `code/python/src/wdp/standalone_calculi/certified_preservers.py`  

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
- **Module**: `WitnessedDifference.CertifiedPreservers`
- **Source File**: `lean4/WitnessedDifference/CertifiedPreservers.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.CertifiedPreservers.form_positive`
- `WitnessedDifference.CertifiedPreservers.form_smul_self`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.CertifiedPreservers` compile cleanly under constructive foundations without unverified placeholders. Tactics rely on exact rational arithmetic, structural induction, and decidable logic.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/standalone_calculi/certified_preservers.py`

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
- **Incoming Parent Nodes**: TFQ-0650
- **Outgoing Downstream Nodes**: TFQ-0652
