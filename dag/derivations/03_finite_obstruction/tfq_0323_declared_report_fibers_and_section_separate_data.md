---
id: "TFQ-0323"
code: "PGW-FO-REPORT-FIBERS-SECTIONS"
title: "declared-report-fibers-and-section-separate-data"
stage: "03_finite_obstruction"
status: "SOURCE_RECORD"
uuid: "58c80ead-818e-5746-a839-d8a7e96f925d"
parents:
  - "TFQ-0322"
children:
  - "TFQ-0324"
ledger_rows:
  - "FO-S000-06"
lean_module: "ProjectionObstruction.Factorization.AuthorizationBoundary"
lean_theorems:
  - "ProjectionObstruction.Factorization.no_report_decision"
  - "ProjectionObstruction.Factorization.report_decision_if_fiber_constant"
python_oracle: "code/python/src/po/core.py"
test_tiers:
  unit: "code/python/tests/unit/test_po_core_unit.py"
  integration: "code/python/tests/integration/test_po_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier1_feature_coverage.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0323] declared-report-fibers-and-section-separate-data

> **Stage**: `03_finite_obstruction` | **Status**: `SOURCE_RECORD`  
> **UUID**: `58c80ead-818e-5746-a839-d8a7e96f925d`  
> **Parent Derivation(s)**: TFQ-0322  
> **Lean 4 Correspondence**: `ProjectionObstruction.Factorization.AuthorizationBoundary` (`lean4/ProjectionObstruction/Factorization/AuthorizationBoundary.lean`)  
> **Python Mechanization**: `code/python/src/po/core.py` (`Refused`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Distinction between report fibers and chosen sections across fiber bundles.

### 1.2 Formal Mathematical Statement
A section s : M -> X of a surjective projection p : X -> M selects a single point per fiber, which does not equal the full fiber p^{-1}(m).

### 1.3 Admitted Structural Imports
- **Admitted**: Surjective maps and right inverses.

### 1.4 Governing Obligation
Declare fibers and sections as distinct geometric objects.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Exact characterization of fiber bundles and section choices over finite bases.
2. **What it does not support**: Continuous section extensions over nontrivial topological obstructions.
3. **The narrowest defensible claim**: Sections select single representatives but do not contract non-trivial fiber subsets.
4. **The next test needed**: Test multi-element fibers and verify that section evaluation misses unselected points.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProjectionObstruction.Factorization.AuthorizationBoundary`
- **Source File**: `lean4/ProjectionObstruction/Factorization/AuthorizationBoundary.lean`

### 2.2 Primary Declarations & Theorems
- `ProjectionObstruction.Factorization.no_report_decision`
- `ProjectionObstruction.Factorization.report_decision_if_fiber_constant`

### 2.3 Axiom Audit & Proof Tactics
All declarations evaluate under standard Lean 4 foundations (`Quot.sound`, `propext`) with zero unproven placeholders (`sorry`), zero `admit`, and zero `Classical.choice`. Proofs evaluate constructively via `omega`, `decide`, or structural induction.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/po/core.py`
- **Callable**: `Refused`

### 3.2 Algorithmic Complexity
O(1) fiber lookup.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Float conversion is rejected by runtime float firewalls (`require_fraction`). Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Treating a section evaluation as an identity on the total space refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Asserting that s(p(x)) = x for non-injective projections.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_po_core_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_po_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier1_feature_coverage.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0322
- **Outgoing Downstream Nodes**: TFQ-0324
