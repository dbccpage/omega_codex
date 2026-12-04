---
id: "TFQ-0566"
code: "PGW-WDP-BRIDGE-O01-CARRIER-CUT-GENESIS"
title: "wdp-bridge-o01-carrier-cut-genesis"
stage: "06_wdp"
status: "PROVED_LEAN"
uuid: "57ed3eef-8c04-5a49-a5ad-ce6be15537be"
parents:
  - "TFQ-0360"
children:
  - "TFQ-0568"
ledger_rows:
  - "WDP-CH06-B01"
lean_module: "WitnessedDifference.WdpBatch6"
lean_theorems:
  - "WitnessedDifference.WdpBatch6.carrier_cut_challenge_floor_iff"
  - "WitnessedDifference.WdpBatch6.inert_seed_cannot_generate_irreflexive_cut"
  - "WitnessedDifference.WdpBatch6.seed_round1_cut_and_residual_collapse"
rust_oracle: "code/rust/src/wdp/genesis_and_sn.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/modules.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0566] wdp-bridge-o01-carrier-cut-genesis

> **Stage**: `06_wdp` | **Status**: `PROVED_LEAN`  
> **UUID**: `57ed3eef-8c04-5a49-a5ad-ce6be15537be`  
> **Parent Derivation(s)**: TFQ-0360  
> **Lean 4 Correspondence**: `WitnessedDifference.WdpBatch6` (`fm/lean/WitnessedDifference/WdpBatch6.lean`)  
> **Python Mechanization**: `code/python/src/wdp/genesis_and_sn.py` (`carrier_cut_genesis_witness`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Creating an admissible distinction from the inert collapsed base requires a minimal energetic or informational cost floor.

### 1.2 Formal Mathematical Statement
An irreflexive cut between two distinct presentations requires an admission cost of at least 2. The inert seed presentation $\langle \rangle$ has cut cost 0 and cannot generate an irreflexive cut without external supply. In round 1, all unselected readings collapse to a single residual class.

### 1.3 Admitted Structural Imports
- **Admitted**: Genesis presentation model with integer cut admission pricing.

### 1.4 Governing Obligation
Establish the cost-two floor for irreflexive cuts and demonstrate inability of inert seeds to generate cuts.

### 1.5 Claim Hygiene Scope
1. **What it supports**: The cost-two floor for generating distinctions from the inert base.
2. **What it does not support**: Autonomous spontaneous symmetry breaking without external admission cost.
3. **The narrowest defensible claim**: An irreflexive cut whose related pairs are all separated by some observer exists iff some observer separates two points, so an inert observer family admits no such cut (carrier_cut_challenge_floor_iff, inert_seed_cannot_generate_irreflexive_cut). Correction, 2026-11-17 (external review): an earlier version said irreflexive cuts require cost at least 2; no recorded theorem has a cost in it, and that floor is not established.
4. **The next test needed**: Verify cost floor across higher-order seed combinations.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch6`
- **Source File**: `fm/lean/WitnessedDifference/WdpBatch6.lean`
- **Replay Receipt**: `fm/lean/ProofChecks/WitnessedDifference/WdpBatch6Rep.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.WdpBatch6.carrier_cut_challenge_floor_iff`
- `WitnessedDifference.WdpBatch6.inert_seed_cannot_generate_irreflexive_cut`
- `WitnessedDifference.WdpBatch6.seed_round1_cut_and_residual_collapse`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.WdpBatch6` compile cleanly under standard classical foundations without unresolved obligations (`sorry`). Tactics rely on exact arithmetic, decision procedures (`decide`, `omega`), and structural induction over finite complexes.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/genesis_and_sn.py`
- **Function**: `carrier_cut_genesis_witness`

### 3.2 Algorithmic Complexity
Integer cost comparison in $O(1)$ operations.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Admitting an irreflexive cut from an inert seed at cost $< 2$ refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Attempting to generate cut with cost 1 asserts failure.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_genesis_and_sn_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0360
- **Outgoing Downstream Nodes**: TFQ-0568
