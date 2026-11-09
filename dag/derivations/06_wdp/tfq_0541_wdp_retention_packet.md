---
id: "TFQ-0541"
code: "PGW-WDP-RETENTION-PACKET"
title: "wdp-retention-packet"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "6a969a37-34b0-5ebb-afd4-2c1b3e6ae684"
parents:
  - "TFQ-0540"
children:
  - "TFQ-0542"
ledger_rows:
  - "WDP-CH03-P02"
lean_module: "WitnessedDifference.BehavioralQuotient"
lean_theorems:
  - "WitnessedDifference.BehavioralQuotient.greatest_invariant_relation"
python_oracle: "code/python/src/wdp/chapters/ch03_symmetry_retention.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_01_to_05_unit.py"
  integration: "code/python/tests/integration/test_canonical_chapters_lean_receipt_parity.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_chapter_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0541] wdp-retention-packet

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `6a969a37-34b0-5ebb-afd4-2c1b3e6ae684`  
> **Parent Derivation(s)**: TFQ-0540  
> **Lean 4 Correspondence**: `WitnessedDifference.BehavioralQuotient` (`lean4/WitnessedDifference/BehavioralQuotient.lean`)  
> **Python Mechanization**: `code/python/src/wdp/chapters/ch03_symmetry_retention.py` (`partition_refinement_congruence`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Retaining behavioral distinctions across updates requires quotienting by update-congruent bisimulations.

### 1.2 Formal Mathematical Statement
For a finite automaton with states $S$, alphabet $\Sigma$, transition $\delta$, and readout $\gamma$, the coarsest bisimulation $\sim$ partitions $S$ such that $s_1 \sim s_2 \implies \gamma(s_1) = \gamma(s_2) \wedge \forall a \in \Sigma, \delta(s_1, a) \sim \delta(s_2, a)$.

### 1.3 Admitted Structural Imports
- **Admitted**: Finite transition systems and partition refinement algorithms.

### 1.4 Governing Obligation
Compute coarsest behavioral quotient to establish minimal retention requirements.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Existence and uniqueness of maximal behavioral equivalence partition.
2. **What it does not support**: Infinite-state dynamical attractors or non-computable transition semantics.
3. **The narrowest defensible claim**: Hopcroft partition refinement computes the unique coarsest update-congruent quotient on finite systems.
4. **The next test needed**: Stress-testing on cyclic automata with redundant clone states.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.BehavioralQuotient`
- **Source File**: `lean4/WitnessedDifference/BehavioralQuotient.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.BehavioralQuotient.greatest_invariant_relation`

### 2.3 Axiom Audit & Proof Tactics
All theorems compile cleanly under standard foundations (`propext`, `Quot.sound`, `Classical.choice`) with zero unproven placeholders (`sorry`). Proof tactics rely on constructive case analysis, discrete arithmetic (`omega`, `decide`), and induction over finite carriers.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/chapters/ch03_symmetry_retention.py`
- **Function**: `partition_refinement_congruence`

### 3.2 Algorithmic Complexity
Time $O(|\Sigma| \cdot |S| \log |S|)$; Space $O(|S|)$ partition blocks.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Exhibiting two bisimilar states with different observable traces refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Testing distinct terminal states asserting they never merge into a common block.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_canonical_chapters_01_to_05_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_canonical_chapters_lean_receipt_parity.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_chapter_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0540
- **Outgoing Downstream Nodes**: TFQ-0542
