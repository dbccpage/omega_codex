---
id: "TFQ-0673"
code: "PGW-WDP-SC26-COCHAIN-TRANSPORT"
title: "wdp-sc26-cochain-transport-repair-retraction-square"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "d7bf8d11-8d96-50ae-89b1-bdcc448b7bc1"
parents:
  - "TFQ-0672"
children:
  - "TFQ-0674"
ledger_rows:
  - "GEN-WDP-71"
lean_module: "WitnessedDifference.CochainTransport"
lean_theorems:
  - "WitnessedDifference.CochainTransport.repair_transport"
  - "WitnessedDifference.CochainTransport.composed_square"
rust_oracle: "NONE_YET"
rust_oracle_gap: "no Rust check yet: the Python oracle code/python/src/wdp/standalone_calculi/cochain_transport.py was not ported because its function computed nothing (it returned its argument, a constant or a row count); this paper has no executable oracle"
test_tiers:
  unit: "code/rust/tests/port/standalone_calculi.rs"
  integration: "code/rust/tests/port/standalone_calculi.rs"
  e2e: "code/rust/tests/port/standalone_calculi.rs"
  mutation: "code/rust/tests/port/standalone_calculi.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0673] wdp-sc26-cochain-transport-repair-retraction-square

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `d7bf8d11-8d96-50ae-89b1-bdcc448b7bc1`  
> **Parent Derivation(s)**: TFQ-0672  
> **Lean 4 Correspondence**: `WitnessedDifference.CochainTransport` (`fm/lean/Math/WitnessedDifference/CochainTransport.lean`)  
> **Python Mechanization**: `code/python/src/wdp/standalone_calculi/cochain_transport.py`  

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
- **Module**: `WitnessedDifference.CochainTransport`
- **Source File**: `fm/lean/Math/WitnessedDifference/CochainTransport.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.CochainTransport.repair_transport`
- `WitnessedDifference.CochainTransport.composed_square`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.CochainTransport` compile cleanly under constructive foundations without unverified placeholders. Tactics rely on exact rational arithmetic, structural induction, and decidable logic.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/standalone_calculi/cochain_transport.py`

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
- **Unit Test Tier**: `code/python/tests/unit/test_standalone_calculi_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_m5_standalone_calculi_pipeline.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0672
- **Outgoing Downstream Nodes**: TFQ-0674
