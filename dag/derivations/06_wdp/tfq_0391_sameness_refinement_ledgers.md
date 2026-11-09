---
id: "TFQ-0391"
code: "PG-GEN-SAMENESS-REFINEMENTS"
title: "sameness-refinement-ledgers"
stage: "06_wdp"
status: "OPEN_OBLIGATION"
uuid: "0e1431f4-8386-5b19-bd8d-4ce1f323a574"
parents:
  - "TFQ-0390"
children:
  - "TFQ-0544"
ledger_rows:
  - "GEN-CH04-S01"
lean_module: "WitnessedDifference.WdpBatch4"
lean_theorems:
  - "WitnessedDifference.WdpBatch4.same22_implies_same23"
  - "WitnessedDifference.WdpBatch4.same23_preserves_loops"
  - "WitnessedDifference.WdpBatch4.same23_preserves_two_way"
  - "WitnessedDifference.WdpBatch4.same23_preserves_around"
  - "WitnessedDifference.WdpBatch4.same24_balances_iff"
  - "WitnessedDifference.WdpBatch4.same25_balances_iff"
python_oracle: "code/python/src/wdp/sameness_and_refinement.py"
test_tiers:
  unit: "code/python/tests/unit/test_sameness_and_refinement_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0391] sameness-refinement-ledgers

> **Stage**: `06_wdp` | **Status**: `OPEN_OBLIGATION`  
> **UUID**: `0e1431f4-8386-5b19-bd8d-4ce1f323a574`  
> **Parent Derivation(s)**: TFQ-0390  
> **Lean 4 Correspondence**: `WitnessedDifference.WdpBatch4` (`lean4/WitnessedDifference/WdpBatch4.lean`)  
> **Python Mechanization**: `code/python/src/wdp/sameness_and_refinement.py` (`triangle_circulation`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Genesis equivalence relations admit hierarchical refinements that progressively control cohomological excess on cycles.

### 1.2 Formal Mathematical Statement
Genesis sameness relations satisfy the strict refinement chain $\mathrm{Same22} \Rightarrow \mathrm{Same23} \Rightarrow \mathrm{Same24} \Rightarrow \mathrm{Same25}$. Relation $\mathrm{Same23}$ preserves loop excess $e(x, x)$, two-way sum $e(x, y) + e(y, x)$, and triangle circulation $e(x, y) + e(y, z) + e(z, x)$. Relations $\mathrm{Same24}$ and $\mathrm{Same25}$ enforce exact balance conditions on filled simplicial faces.

### 1.3 Admitted Structural Imports
- **Admitted**: Pairwise evaluation excess functions $e : X 	imes X 	o \mathbb{Q}$.

### 1.4 Governing Obligation
Establish implication hierarchy and excess preservation laws across Genesis sameness relations.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Systematic preservation of 1-cycle circulations under sameness relation refinement.
2. **What it does not support**: Automatic coboundary triviality without attaching 2-cells.
3. **The narrowest defensible claim**: Relation $\mathrm{Same23}$ preserves triangle circulations, while $\mathrm{Same24}$ and $\mathrm{Same25}$ enforce facial balance.
4. **The next test needed**: Evaluate excess preservation across multi-hop cycle configurations in random graphs.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch4`
- **Source File**: `lean4/WitnessedDifference/WdpBatch4.lean`
- **Replay Receipt**: `lean4/WitnessedDifference/WdpBatch4Rep.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.WdpBatch4.same22_implies_same23`
- `WitnessedDifference.WdpBatch4.same23_preserves_loops`
- `WitnessedDifference.WdpBatch4.same23_preserves_two_way`
- `WitnessedDifference.WdpBatch4.same23_preserves_around`
- `WitnessedDifference.WdpBatch4.same24_balances_iff`
- `WitnessedDifference.WdpBatch4.same25_balances_iff`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.WdpBatch4` compile cleanly under standard classical foundations without unresolved obligations (`sorry`). Tactics rely on exact arithmetic, decision procedures (`decide`, `omega`), and structural induction over finite complexes.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/sameness_and_refinement.py`
- **Function**: `triangle_circulation`

### 3.2 Algorithmic Complexity
Cycle circulation summation in $O(1)$ rational additions.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Exhibiting an instance where $\mathrm{Same23}$ holds but triangle circulation is not preserved refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Perturbing edge excess asserts circulation change under broken sameness.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_sameness_and_refinement_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0390
- **Outgoing Downstream Nodes**: TFQ-0544
