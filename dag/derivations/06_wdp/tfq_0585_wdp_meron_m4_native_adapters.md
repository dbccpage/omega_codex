---
id: "TFQ-0585"
code: "PGW-WDP-MERON-M4-NATIVE-ADAPTERS"
title: "wdp-meron-m4-native-adapters"
stage: "06_wdp"
status: "PROVED_LEAN"
uuid: "4f9bf379-fbea-56f1-a498-21c5f93b75a3"
parents:
  - "TFQ-0581"
children:
  - "TFQ-0586"
ledger_rows:
  - "WDP-CH06-M01"
lean_module: "WitnessedDifference.WdpBatch6"
lean_theorems:
  - "WitnessedDifference.WdpBatch6.meron_plaquette_syndrome_adapter_sound"
  - "WitnessedDifference.WdpBatch6.meron_single_bond_exact_recovery"
  - "WitnessedDifference.WdpBatch6.meron_quotient_class_ne_physical_operator"
python_oracle: "code/python/src/wdp/discrete_gauge_and_topology.py"
test_tiers:
  unit: "code/python/tests/unit/test_discrete_gauge_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0585] wdp-meron-m4-native-adapters

> **Stage**: `06_wdp` | **Status**: `PROVED_LEAN`  
> **UUID**: `4f9bf379-fbea-56f1-a498-21c5f93b75a3`  
> **Parent Derivation(s)**: TFQ-0581  
> **Lean 4 Correspondence**: `WitnessedDifference.WdpBatch6` (`lean4/WitnessedDifference/WdpBatch6.lean`)  
> **Python Mechanization**: `code/python/src/wdp/discrete_gauge_and_topology.py` (`meron_plaquette_syndrome_recovery`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
On discrete lattice models, localized Meron defects produce syndrome signatures that permit exact single-bond recovery.

### 1.2 Formal Mathematical Statement
On a 1D chain of plaquettes over $\mathbb{Z}_2$, a single bond flip between adjacent plaquettes $p_1$ and $p_2$ produces exactly two flipped plaquette syndromes ($s_{p_1} = 1, s_{p_2} = 1$). The native adapter reconstructs the flipped bond index as $\min(p_1, p_2)$ with zero error. The quotient defect class strictly separates from physical operator flips.

### 1.3 Admitted Structural Imports
- **Admitted**: 1D plaquette lattice with $\mathbb{Z}_2$ boundary syndromes.

### 1.4 Governing Obligation
Establish soundness and uniqueness of single-bond recovery from adjacent plaquette syndromes.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Exact inversion of adjacent plaquette syndromes to identify unique single bond errors.
2. **What it does not support**: Recovery of arbitrary multi-bond errors exceeding code distance.
3. **The narrowest defensible claim**: Adjacent dual plaquette syndromes uniquely identify the intermediate flipped bond.
4. **The next test needed**: Test recovery across 2D plaquette grids with boundary conditions.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch6`
- **Source File**: `lean4/WitnessedDifference/WdpBatch6.lean`
- **Replay Receipt**: `lean4/WitnessedDifference/WdpBatch6Rep.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.WdpBatch6.meron_plaquette_syndrome_adapter_sound`
- `WitnessedDifference.WdpBatch6.meron_single_bond_exact_recovery`
- `WitnessedDifference.WdpBatch6.meron_quotient_class_ne_physical_operator`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.WdpBatch6` compile cleanly under standard classical foundations without unresolved obligations (`sorry`). Tactics rely on exact arithmetic, decision procedures (`decide`, `omega`), and structural induction over finite complexes.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/discrete_gauge_and_topology.py`
- **Function**: `meron_plaquette_syndrome_recovery`

### 3.2 Algorithmic Complexity
Syndrome scan in $O(|P|)$ where $|P|$ is plaquette count.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Exhibiting two adjacent flipped syndromes with no corresponding shared bond refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Passing non-adjacent flipped syndromes asserts recovery failure (empty tuple).

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_discrete_gauge_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0581
- **Outgoing Downstream Nodes**: TFQ-0586
