---
id: "TFQ-0539"
code: "PGW-WDP-SEVEN-WITNESS-ROLES"
title: "wdp-seven-witness-roles"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "3b6acf08-795d-531f-8426-d409992edcae"
parents:
  - "TFQ-0538"
children:
  - "TFQ-0540"
ledger_rows:
  - "WDP-CH02-P01"
lean_module: "RetentionAndRefusal"
lean_theorems:
  - "OmegaCodex.RetentionAndRefusal.silent_eq_metaMarker"
  - "OmegaCodex.RetentionAndRefusal.nonreify_data_preserved_on_dup"
python_oracle: "code/python/src/wdp/chapters/ch02_residuals_witness.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_01_to_05_unit.py"
  integration: "code/python/tests/integration/test_canonical_chapters_lean_receipt_parity.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_chapter_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0539] wdp-seven-witness-roles

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `3b6acf08-795d-531f-8426-d409992edcae`  
> **Parent Derivation(s)**: TFQ-0538  
> **Lean 4 Correspondence**: `WitnessedDifference.FiniteDistinction` (`lean4/WitnessedDifference/FiniteDistinction.lean`)  
> **Python Mechanization**: `code/python/src/wdp/chapters/ch02_residuals_witness.py` (`evaluate_ch02`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Witness data across constructive difference calculations serve seven distinct typed roles: Registration, Distinction, Residual, Observation, Evaluation, Reaccess, and Receipt.

### 1.2 Formal Mathematical Statement
Every witness token $w$ belongs to exactly one role $r \in \mathcal{R}_7$. Cross-role coercion without a declared typed adapter fails closed with refusal code $\mathrm{SCOPE\_VIOLATION}$.

### 1.3 Admitted Structural Imports
- **Admitted**: Typed token registry and cryptographic SHA-256 payload digest verification.

### 1.4 Governing Obligation
Enforce strict isolation among the seven witness roles and refuse silent type coercion.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Type safety and non-conflation of raw observations with certified evaluation receipts.
2. **What it does not support**: Automatic type inference or implicit semantic subsumption across role boundaries.
3. **The narrowest defensible claim**: All 42 off-diagonal witness role coercions refuse fail-closed without an explicit declared adapter hypothesis.
4. **The next test needed**: Adversarial mutation test injecting forged role tags into receipt validators.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `RetentionAndRefusal`
- **Source File**: `lean4/RetentionAndRefusal.lean`

### 2.2 Primary Declarations & Theorems
- `OmegaCodex.RetentionAndRefusal.silent_eq_metaMarker`
- `OmegaCodex.RetentionAndRefusal.nonreify_data_preserved_on_dup`

### 2.3 Axiom Audit & Proof Tactics
All theorems compile cleanly under standard foundations (`propext`, `Quot.sound`, `Classical.choice`) with zero unproven placeholders (`sorry`). Proof tactics rely on constructive case analysis, discrete arithmetic (`omega`, `decide`), and induction over finite carriers.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/chapters/ch02_residuals_witness.py`
- **Function**: `evaluate_ch02`

### 3.2 Algorithmic Complexity
Time $O(1)$ tag lookup and $O(B)$ hashing where $B$ is payload byte length; Space $O(1)$ token overhead.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Coercing an Observation token into an Evaluation receipt without adapter refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Attempting role transition on modified digest payload asserts immediate refusal.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_canonical_chapters_01_to_05_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_canonical_chapters_lean_receipt_parity.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_chapter_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0538
- **Outgoing Downstream Nodes**: TFQ-0540
