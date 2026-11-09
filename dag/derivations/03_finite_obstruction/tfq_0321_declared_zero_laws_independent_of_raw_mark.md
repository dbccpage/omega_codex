---
id: "TFQ-0321"
code: "PGW-FO-INDEPENDENT-ZERO-LAWS"
title: "declared-zero-laws-independent-of-raw-mark"
stage: "03_finite_obstruction"
status: "SOURCE_RECORD"
uuid: "27f1730f-a4dd-529f-92cb-16517b7dabca"
parents:
  - "TFQ-0320"
children:
  - "TFQ-0322"
ledger_rows:
  - "FO-S000-04"
lean_module: "ProjectionObstruction.DualWitness.ZeroGap"
lean_theorems:
  - "ProjectionObstruction.DualWitness.zero_gap_identity"
  - "ProjectionObstruction.DualWitness.certificate_optimality"
python_oracle: "code/python/src/po/core.py"
test_tiers:
  unit: "code/python/tests/unit/test_po_core_unit.py"
  integration: "code/python/tests/integration/test_cross_language_parity.py"
  e2e: "code/python/tests/e2e/test_tier2_boundary_corner_cases.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0321] declared-zero-laws-independent-of-raw-mark

> **Stage**: `03_finite_obstruction` | **Status**: `SOURCE_RECORD`  
> **UUID**: `27f1730f-a4dd-529f-92cb-16517b7dabca`  
> **Parent Derivation(s)**: TFQ-0320  
> **Lean 4 Correspondence**: `ProjectionObstruction.DualWitness.ZeroGap` (`lean4/ProjectionObstruction/DualWitness/ZeroGap.lean`)  
> **Python Mechanization**: `code/python/src/po/core.py` (`GaussianRational`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Neutral zero laws across linear difference systems independent of mark data.

### 1.2 Formal Mathematical Statement
The additive neutral identity 0 and zero duality gap relation primal = dual -> primal - dual = 0 hold independently of particular valuation baselines.

### 1.3 Admitted Structural Imports
- **Admitted**: Abelian group axioms and exact rational subtraction.

### 1.4 Governing Obligation
Keep declared zero laws structurally isolated from contingent mark representations.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Neutral identity and subtraction laws over exact discrete algebraic systems.
2. **What it does not support**: Asymptotic limits or floating point representations with non-zero machine epsilon.
3. **The narrowest defensible claim**: Exact integer and rational subtraction satisfies x - x = 0 without error bounds.
4. **The next test needed**: Subject zero checks to perturbed non-zero inputs asserting refusal.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProjectionObstruction.DualWitness.ZeroGap`
- **Source File**: `lean4/ProjectionObstruction/DualWitness/ZeroGap.lean`

### 2.2 Primary Declarations & Theorems
- `ProjectionObstruction.DualWitness.zero_gap_identity`
- `ProjectionObstruction.DualWitness.certificate_optimality`

### 2.3 Axiom Audit & Proof Tactics
All declarations evaluate under standard Lean 4 foundations (`Quot.sound`, `propext`) with zero unproven placeholders (`sorry`), zero `admit`, and zero `Classical.choice`. Proofs evaluate constructively via `omega`, `decide`, or structural induction.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/po/core.py`
- **Callable**: `GaussianRational`

### 3.2 Algorithmic Complexity
O(1) arithmetic operations.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Float conversion is rejected by runtime float firewalls (`require_fraction`). Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Finding non-zero residual for identical primal and dual values refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Floating point subtractive cancellation yielding non-zero discrepancy.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_po_core_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_cross_language_parity.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier2_boundary_corner_cases.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0320
- **Outgoing Downstream Nodes**: TFQ-0322
