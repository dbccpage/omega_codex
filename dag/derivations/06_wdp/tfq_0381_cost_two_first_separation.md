---
id: "TFQ-0381"
code: "PG-GEN-COLLAPSE-AND-FIRST-SEPARATION"
title: "cost-two-first-separation"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "f39dea0e-e068-5840-846a-9de7b7c858cf"
parents:
  - "TFQ-0380"
children:
  - "TFQ-0382"
  - "TFQ-2002"
ledger_rows:
  - "GEN-CH08-F01"
lean_module: "WitnessedDifference.WdpBatch8"
lean_theorems:
  - "WitnessedDifference.WdpBatch8.first_separation_cost_two_floor"
  - "WitnessedDifference.WdpBatch8.first_separation_six_mu1_ties_and_two_mu2_unary_minima"
python_oracle: "code/python/src/wdp/genesis_and_sn.py"
test_tiers:
  unit: "code/python/tests/unit/test_genesis_and_sn_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0381] cost-two-first-separation

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `f39dea0e-e068-5840-846a-9de7b7c858cf`  
> **Parent Derivation(s)**: TFQ-0380  
> **Lean 4 Correspondence**: `WitnessedDifference.WdpBatch8` (`lean4/WitnessedDifference/WdpBatch8.lean`)  
> **Python Mechanization**: `code/python/src/wdp/genesis_and_sn.py` (`first_separation_cost_floor`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
First separation of distinct presentations from the collapsed base exhibits an exact cost-two floor and combinatorial degeneracies.

### 1.2 Formal Mathematical Statement
Separating the first distinction from the collapsed substrate requires cost at least 2. In the initial Genesis regime, there exist exactly six $\mu_1$ tied classes and two $\mu_2$ unary minima. Separation cannot occur at cost 1.

### 1.3 Admitted Structural Imports
- **Admitted**: Genesis transition profiles and cost metric valuations over integers.

### 1.4 Governing Obligation
Establish cost-two floor and enumerate the 6 $\mu_1$ ties and 2 $\mu_2$ unary minima.

### 1.5 Claim Hygiene Scope
1. **What it supports**: The cost-two floor and exact degenerate multiplicity counts for first separation.
2. **What it does not support**: Cost-one distinction generation.
3. **The narrowest defensible claim**: First separation requires cost 2, with exactly 6 $\mu_1$ ties and 2 $\mu_2$ unary minima.
4. **The next test needed**: Evaluate secondary separation cost floors across the 6 tied classes.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch8`
- **Source File**: `lean4/WitnessedDifference/WdpBatch8.lean`
- **Replay Receipt**: `lean4/WitnessedDifference/WdpBatch8Rep.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.WdpBatch8.first_separation_cost_two_floor`
- `WitnessedDifference.WdpBatch8.first_separation_six_mu1_ties_and_two_mu2_unary_minima`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.WdpBatch8` compile cleanly under standard classical foundations without unresolved obligations (`sorry`). Tactics rely on exact arithmetic, decision procedures (`decide`, `omega`), and structural induction over finite complexes.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/genesis_and_sn.py`
- **Function**: `first_separation_cost_floor`

### 3.2 Algorithmic Complexity
Combinatorial profile scan in $O(1)$ operations.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Admitting a first separation at cost 1 refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Simulating separation at cost 1 asserts failure.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_genesis_and_sn_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0380
- **Outgoing Downstream Nodes**: TFQ-0382, TFQ-2002
