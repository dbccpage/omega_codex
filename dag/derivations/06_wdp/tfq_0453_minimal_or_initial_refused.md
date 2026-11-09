---
id: "TFQ-0453"
code: "PGW-MINIMAL-OR-INITIAL-REFUSED"
title: "minimal-or-initial-refused"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "677ff5ab-6652-5c00-bbf4-9c8d2c9479d7"
parents:
  - "TFQ-0451"
children:
  - "TFQ-0466"
ledger_rows:
  - "GEN-CH07-M01"
lean_module: "WitnessedDifference.WdpBatch7"
lean_theorems:
  - "WitnessedDifference.WdpBatch7.no_hom_from_self_loop_to_strict_clock"
  - "WitnessedDifference.WdpBatch7.stuttered_adequate_process_not_state_minimal"
python_oracle: "code/python/src/wdp/rejection_and_compression.py"
test_tiers:
  unit: "code/python/tests/unit/test_rejection_and_compression_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0453] minimal-or-initial-refused

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `677ff5ab-6652-5c00-bbf4-9c8d2c9479d7`  
> **Parent Derivation(s)**: TFQ-0451  
> **Lean 4 Correspondence**: `WitnessedDifference.WdpBatch7` (`lean4/WitnessedDifference/WdpBatch7.lean`)  
> **Python Mechanization**: `code/python/src/wdp/rejection_and_compression.py` (`verify_stuttered_process_not_state_minimal`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Observational adequacy does not imply state-minimality when processes admit stuttering or self-loops.

### 1.2 Formal Mathematical Statement
There exists no transition homomorphism from a self-looping state to a strict progress clock: $\mathrm{Hom}(\circlearrowleft, \mathbb{N}_{>0}) = \emptyset$. A stuttered process satisfying observational adequacy is not state-minimal, refuting the assumption that minimal models can be uniquely identified from observations.

### 1.3 Admitted Structural Imports
- **Admitted**: Transition systems and transition-preserving homomorphisms.

### 1.4 Governing Obligation
Establish non-existence of homomorphisms from self-loops to clocks and refute state-minimality.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Refusal of initial or minimal model claims based solely on observational adequacy.
2. **What it does not support**: Existence of unique minimal models in unconstrained transition categories.
3. **The narrowest defensible claim**: Self-loops do not map to strict clocks; adequate stuttered processes are not state-minimal.
4. **The next test needed**: Examine bisimulation quotients across stuttered state machines.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch7`
- **Source File**: `lean4/WitnessedDifference/WdpBatch7.lean`
- **Replay Receipt**: `lean4/WitnessedDifference/WdpBatch7Rep.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.WdpBatch7.no_hom_from_self_loop_to_strict_clock`
- `WitnessedDifference.WdpBatch7.stuttered_adequate_process_not_state_minimal`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.WdpBatch7` compile cleanly under standard classical foundations without unresolved obligations (`sorry`). Tactics rely on exact arithmetic, decision procedures (`decide`, `omega`), and structural induction over finite complexes.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/rejection_and_compression.py`
- **Function**: `verify_stuttered_process_not_state_minimal`

### 3.2 Algorithmic Complexity
Cycle detection in $O(|V| + |E|)$ graph traversal.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Constructing a valid homomorphism from a self-loop to a strict clock refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Asserting that a stuttered process has minimal state count asserts failure.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_rejection_and_compression_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0451
- **Outgoing Downstream Nodes**: TFQ-0466
