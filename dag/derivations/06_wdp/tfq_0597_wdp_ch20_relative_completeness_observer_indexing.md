---
id: "TFQ-0597"
code: "PGW-WDP-RELATIVE-COMPLETENESS"
title: "wdp-ch20-relative-completeness-observer-indexing"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "cfad87c4-0d8a-550f-82cd-e5badc10ba2a"
parents:
  - "TFQ-0596"
children:
  - "TFQ-0554"
ledger_rows:
  - "WDP-CH20-D01"
lean_module: "WitnessedDifference.FaithfulRepresentation"
lean_theorems:
  - "WitnessedDifference.FaithfulRepresentation.transported_sound"
  - "WitnessedDifference.FaithfulRepresentation.solution_iff_certificate"
python_oracle: "code/python/src/wdp/chapters/ch20_relative_completeness.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py"
  integration: "code/python/tests/integration/test_canonical_chapters_lean_receipt_parity.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_chapter_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0597] wdp-ch20-relative-completeness-observer-indexing

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `cfad87c4-0d8a-550f-82cd-e5badc10ba2a`  
> **Parent Derivation(s)**: TFQ-0596  
> **Lean 4 Correspondence**: `WitnessedDifference.FaithfulRepresentation` (`lean4/WitnessedDifference/FaithfulRepresentation.lean`)  
> **Python Mechanization**: `code/python/src/wdp/chapters/ch20_relative_completeness.py` (`evaluate_ch20`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Relative completeness requires that every query submitted to an observer-indexed presentation resolves into one of five mutually exclusive statuses.

### 1.2 Formal Mathematical Statement
Every query $q \in \mathcal{Q}$ evaluates to exactly one status: $\mathrm{CERTIFIED}$, $\mathrm{REFUTED}$, $\mathrm{UNDECIDED\_WITHIN\_BUDGET}$, $\mathrm{REFUSED\_SYNTAX}$, or $\mathrm{OUT\_OF\_PROFILE}$. The 5 statuses form a partition of $\mathcal{Q}$.

### 1.3 Admitted Structural Imports
- **Admitted**: Finite query evaluators and 5-status partition algebra.

### 1.4 Governing Obligation
Ensure decision exhaustiveness across declared query profiles without claiming global unbounded computability.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Exhaustive 5-way partition of query evaluation outcomes.
2. **What it does not support**: Resolution of undecidable propositions beyond resource budgets.
3. **The narrowest defensible claim**: Every query resolves to exactly one of the five declared evaluation statuses.
4. **The next test needed**: Stress-testing on out-of-profile queries asserting clean refusal.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.FaithfulRepresentation`
- **Source File**: `lean4/WitnessedDifference/FaithfulRepresentation.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.FaithfulRepresentation.transported_sound`
- `WitnessedDifference.FaithfulRepresentation.solution_iff_certificate`

### 2.3 Axiom Audit & Proof Tactics
All theorems compile cleanly under standard foundations (`propext`, `Quot.sound`, `Classical.choice`) with zero unproven placeholders (`sorry`). Proof tactics rely on constructive case analysis, discrete arithmetic (`omega`, `decide`), and induction over finite carriers.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/chapters/ch20_relative_completeness.py`
- **Function**: `evaluate_ch20`

### 3.2 Algorithmic Complexity
Time $O(1)$ status classification; Space $O(1)$ status enum.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
A query returning overlapping or undefined statuses refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Submitting malformed query string asserting $\mathrm{REFUSED\_SYNTAX}$.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_canonical_chapters_lean_receipt_parity.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_chapter_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0596
- **Outgoing Downstream Nodes**: TFQ-0554
