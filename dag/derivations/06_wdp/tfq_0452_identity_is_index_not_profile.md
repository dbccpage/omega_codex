---
id: "TFQ-0452"
code: "PGW-IDENTITY-IS-INDEX-NOT-PROFILE"
title: "identity-is-index-not-profile"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "3faf6bec-8e88-51ff-a142-ac2a9644aba1"
parents:
  - "TFQ-0451"
children:
  - "TFQ-0464"
ledger_rows:
  - "GEN-CH07-I01"
lean_module: "WitnessedDifference.WdpBatch7"
lean_theorems:
  - "WitnessedDifference.WdpBatch7.identity_is_index_not_profile_u0f"
  - "WitnessedDifference.WdpBatch7.distinct_indices_can_share_profile"
python_oracle: "code/python/src/wdp/genesis_and_sn.py"
test_tiers:
  unit: "code/python/tests/unit/test_genesis_and_sn_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0452] identity-is-index-not-profile

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `3faf6bec-8e88-51ff-a142-ac2a9644aba1`  
> **Parent Derivation(s)**: TFQ-0451  
> **Lean 4 Correspondence**: `WitnessedDifference.WdpBatch7` (`lean4/WitnessedDifference/WdpBatch7.lean`)  
> **Python Mechanization**: `code/python/src/wdp/genesis_and_sn.py` (`verify_identity_is_index_not_profile`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Token identity in discrete substrates is maintained by an underlying index rather than behavioral observation profiles.

### 1.2 Formal Mathematical Statement
Let $I$ be an index carrier and $U_0^f : I \to \mathcal{O}$ a finite observation map. Distinct indices $i_1 \ne i_2$ can produce identical observation profiles: $U_0^f(i_1) = U_0^f(i_2)$. Equating observation profile equality with token identity is invalid.

### 1.3 Admitted Structural Imports
- **Admitted**: Indexed presentation substrate and finite observation functions.

### 1.4 Governing Obligation
Construct distinct indices that share identical observation profiles.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Separation of substrate index identity from behavioral observation profiles.
2. **What it does not support**: Reconstruction of token identity from observation profiles alone.
3. **The narrowest defensible claim**: Token identity is an index; distinct tokens can share identical observation profiles.
4. **The next test needed**: Evaluate multi-observer profiles across indexed tokens.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch7`
- **Source File**: `lean4/WitnessedDifference/WdpBatch7.lean`
- **Replay Receipt**: `lean4/WitnessedDifference/WdpBatch7Rep.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.WdpBatch7.identity_is_index_not_profile_u0f`
- `WitnessedDifference.WdpBatch7.distinct_indices_can_share_profile`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.WdpBatch7` compile cleanly under standard classical foundations without unresolved obligations (`sorry`). Tactics rely on exact arithmetic, decision procedures (`decide`, `omega`), and structural induction over finite complexes.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/genesis_and_sn.py`
- **Function**: `verify_identity_is_index_not_profile`

### 3.2 Algorithmic Complexity
Profile lookup in $O(1)$ operations.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Demonstrating in this discrete setting that any two tokens sharing observation profiles must have identical indices refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Equating identical profiles with index equality asserts false.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_genesis_and_sn_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0451
- **Outgoing Downstream Nodes**: TFQ-0464
