---
id: "TFQ-0320"
code: "PGW-FO-RAW-DISTINCTION"
title: "raw-distinction-without-treating-two-marks"
stage: "03_finite_obstruction"
status: "SOURCE_RECORD"
uuid: "bd081d24-638c-53a9-aa58-ee6d655cd23b"
parents:
  - "TFQ-0319"
children:
  - "TFQ-0321"
ledger_rows:
  - "FO-S000-03"
lean_module: "ProjectionObstruction.DualWitness.ZeroGap"
lean_theorems:
  - "ProjectionObstruction.DualWitness.zero_gap_identity"
python_oracle: "code/python/src/po/core.py"
test_tiers:
  unit: "code/python/tests/unit/test_po_core_unit.py"
  integration: "code/python/tests/integration/test_cross_language_parity.py"
  e2e: "code/python/tests/e2e/test_tier2_boundary_corner_cases.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0320] raw-distinction-without-treating-two-marks

> **Stage**: `03_finite_obstruction` | **Status**: `SOURCE_RECORD`  
> **UUID**: `bd081d24-638c-53a9-aa58-ee6d655cd23b`  
> **Parent Derivation(s)**: TFQ-0319  
> **Lean 4 Correspondence**: `ProjectionObstruction.DualWitness.ZeroGap` (`lean4/ProjectionObstruction/DualWitness/ZeroGap.lean`)  
> **Python Mechanization**: `code/python/src/po/core.py` (`require_vector`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Distinction steps on finite discrete carriers prior to assuming two marks.

### 1.2 Formal Mathematical Statement
A distinction step on a discrete carrier partition establishes apartness without requiring an external metric space.

### 1.3 Admitted Structural Imports
- **Admitted**: Finite carrier set X and partition quotient ~.

### 1.4 Governing Obligation
Maintain distinction steps on a finite carrier without importing two-mark assumptions.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Partition-based distinction without metric or coordinate embedding.
2. **What it does not support**: Continuous topological separation axioms T1 through T4.
3. **The narrowest defensible claim**: Finite set partition equivalence classes separate non-equivalent elements constructively.
4. **The next test needed**: Assert failure when non-separated elements are asserted as apart.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProjectionObstruction.DualWitness.ZeroGap`
- **Source File**: `lean4/ProjectionObstruction/DualWitness/ZeroGap.lean`

### 2.2 Primary Declarations & Theorems
- `ProjectionObstruction.DualWitness.zero_gap_identity`

### 2.3 Axiom Audit & Proof Tactics
All declarations evaluate under standard Lean 4 foundations (`Quot.sound`, `propext`) with zero unproven placeholders (`sorry`), zero `admit`, and zero `Classical.choice`. Proofs evaluate constructively via `omega`, `decide`, or structural induction.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/po/core.py`
- **Callable**: `require_vector`

### 3.2 Algorithmic Complexity
O(|X|) set membership inspection.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Float conversion is rejected by runtime float firewalls (`require_fraction`). Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
An algorithm classifying equivalent points as apart refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Conflating identical carrier points under partition maps.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_po_core_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_cross_language_parity.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier2_boundary_corner_cases.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0319
- **Outgoing Downstream Nodes**: TFQ-0321
