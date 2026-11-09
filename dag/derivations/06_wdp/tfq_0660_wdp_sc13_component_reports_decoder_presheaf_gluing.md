---
id: "TFQ-0660"
code: "PGW-WDP-SC13-COMP-REPORTS"
title: "wdp-sc13-component-reports-decoder-presheaf-gluing"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "968eaa5d-d669-5fcc-8313-61a44c7131ec"
parents:
  - "TFQ-0659"
children:
  - "TFQ-0661"
ledger_rows:
  - "DP-1"
  - "DP-2"
  - "DP-6"
lean_module: "WitnessedDifference.ComponentReports"
lean_theorems:
  - "WitnessedDifference.ComponentReports.decoder_exists_iff_fiber_constant"
  - "WitnessedDifference.ComponentReports.decoder_unique"
python_oracle: "code/python/src/wdp/standalone_calculi/component_reports.py"
test_tiers:
  unit: "code/python/tests/unit/test_quantum_supplements_unit.py"
  integration: "code/python/tests/integration/test_m5_quantum_supplements_pipeline.py"
  e2e: "code/python/tests/e2e/test_e2e_m5_quantum_state_discrimination.py"
  mutation: "code/python/tests/mutation/test_adversarial_m5_float_firewall_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0660] wdp-sc13-component-reports-decoder-presheaf-gluing

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `968eaa5d-d669-5fcc-8313-61a44c7131ec`  
> **Parent Derivation(s)**: TFQ-0659  
> **Lean 4 Correspondence**: `WitnessedDifference.ComponentReports` (`lean4/WitnessedDifference/ComponentReports.lean`)  
> **Python Mechanization**: `code/python/src/wdp/standalone_calculi/component_reports.py`  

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
- **Module**: `WitnessedDifference.ComponentReports`
- **Source File**: `lean4/WitnessedDifference/ComponentReports.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.ComponentReports.decoder_exists_iff_fiber_constant`
- `WitnessedDifference.ComponentReports.decoder_unique`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.ComponentReports` compile cleanly under constructive foundations without unverified placeholders. Tactics rely on exact rational arithmetic, structural induction, and decidable logic.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/standalone_calculi/component_reports.py`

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
- **Incoming Parent Nodes**: TFQ-0659
- **Outgoing Downstream Nodes**: TFQ-0661
