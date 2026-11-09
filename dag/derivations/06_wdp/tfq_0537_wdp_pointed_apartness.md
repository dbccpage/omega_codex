---
id: "TFQ-0537"
code: "PGW-WDP-POINTED-APARTNESS"
title: "wdp-pointed-apartness"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "2048523c-d29b-5a9b-bf70-5fb66f0dcbaa"
parents:
  - "TFQ-0536"
children:
  - "TFQ-0538"
ledger_rows:
  - "WDP-CH01-P02"
lean_module: "WitnessedDifference.PointedRelation"
lean_theorems:
  - "WitnessedDifference.PointedRelation.pointed_relation_independence_fin"
  - "WitnessedDifference.PointedRelation.pointed_relation_independence"
  - "WitnessedDifference.PointedRelation.self_loop_countermodel"
  - "WitnessedDifference.PointedRelation.empty_two_countermodel"
python_oracle: "code/python/src/wdp/chapters/ch01_admitted_cut.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_01_to_05_unit.py"
  integration: "code/python/tests/integration/test_canonical_chapters_lean_receipt_parity.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_chapter_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0537] wdp-pointed-apartness

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `2048523c-d29b-5a9b-bf70-5fb66f0dcbaa`  
> **Parent Derivation(s)**: TFQ-0536  
> **Lean 4 Correspondence**: `WitnessedDifference.PointedRelation` (`lean4/WitnessedDifference/PointedRelation.lean`)  
> **Python Mechanization**: `code/python/src/wdp/chapters/ch01_admitted_cut.py` (`evaluate_ch01`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
On a finite carrier X, a pointed binary relation (X, R, a, b) with designated pair a, b evaluates whether relational separation conditions entail global irreflexivity or symmetry.

### 1.2 Formal Mathematical Statement
For a pointed relation $(X, R, a, b)$ on a finite carrier $X$, the condition $R(a, b)$ does not entail $a \ne b$, and $a \ne b$ does not entail $R(a, b)$. Explicit countermodels on $\mathrm{Fin}(1)$ and $\mathrm{Fin}(2)$ establish complete logical independence between global relational properties and pointed separation.

### 1.3 Admitted Structural Imports
- **Admitted**: Finite index sets $\mathrm{Fin}(1)$ and $\mathrm{Fin}(2)$ with decidable equality.

### 1.4 Governing Obligation
Maintain local separation without inferring global irreflexivity or symmetry across the carrier.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Logical independence of pointed relational distinction from global reflexivity and symmetry on finite carriers.
2. **What it does not support**: Existence of an ambient topological metric, continuum ordering, or canonical coordinates.
3. **The narrowest defensible claim**: On $\mathrm{Fin}(1)$ and $\mathrm{Fin}(2)$, pointed relational distinction is independent of global reflexivity and symmetry.
4. **The next test needed**: Algorithmic enumeration of pointed binary relation equivalence classes on $\mathrm{Fin}(3)$.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.PointedRelation`
- **Source File**: `lean4/WitnessedDifference/PointedRelation.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.PointedRelation.pointed_relation_independence_fin`
- `WitnessedDifference.PointedRelation.pointed_relation_independence`
- `WitnessedDifference.PointedRelation.self_loop_countermodel`
- `WitnessedDifference.PointedRelation.empty_two_countermodel`

### 2.3 Axiom Audit & Proof Tactics
All theorems compile cleanly under standard foundations (`propext`, `Quot.sound`, `Classical.choice`) with zero unproven placeholders (`sorry`). Proof tactics rely on constructive case analysis, discrete arithmetic (`omega`, `decide`), and induction over finite carriers.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/chapters/ch01_admitted_cut.py`
- **Function**: `evaluate_ch01`

### 3.2 Algorithmic Complexity
Time $O(|X|^2)$ to evaluate relational properties; Space $O(|X|^2)$ for adjacency representation.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Exhibiting a finite carrier where pointed separation forces global symmetry refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Passing symmetric relations where $R(a, b) = R(b, a)$ to assert distinction between symmetric and asymmetric cases.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_canonical_chapters_01_to_05_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_canonical_chapters_lean_receipt_parity.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_chapter_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0536
- **Outgoing Downstream Nodes**: TFQ-0538
