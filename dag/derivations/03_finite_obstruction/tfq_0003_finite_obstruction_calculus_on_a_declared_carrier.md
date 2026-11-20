---
id: "TFQ-0003"
code: "PGW-FO-CARRIER-SIGNATURE"
title: "finite-obstruction-calculus-on-a-declared-carrier"
stage: "03_finite_obstruction"
status: "OPEN_OBLIGATION"
uuid: "da17a26b-624d-5a88-9183-1ef5a3ddf622"
parents:
  - "TFQ-0002"
children:
  - "TFQ-0319"
  - "TFQ-0600"
ledger_rows:
  - "FO-S000-01"
lean_module: "ProjectionObstruction.DualWitness.ZeroGap"
lean_theorems:
  - "ProjectionObstruction.DualWitness.zero_gap_identity"
  - "ProjectionObstruction.DualWitness.certificate_optimality"
  - "ProjectionObstruction.DualWitness.triangle_witness_is_cocycle"
  - "ProjectionObstruction.DualWitness.triangle_weak_duality"
  - "ProjectionObstruction.DualWitness.triangle_certificate_optimal"
rust_oracle: "code/rust/src/po/core_types.rs"
test_tiers:
  unit: "code/rust/tests/port/po/unit.rs"
  integration: "code/rust/tests/port/po/integration.rs"
  e2e: "code/rust/tests/port/po/e2e.rs"
  mutation: "code/rust/tests/port/po/mutation.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0003] finite-obstruction-calculus-on-a-declared-carrier

The [TFQM two-complex crosswalk](../integration/tfqm/stage_03_finite_obstruction.md)
identifies the Lean proof and executable Rust cases for the unit-weight triangle
of mass 2 and unfilled four-cycle of mass 1. The original `ZeroGap` module
below uses a cyclic triangle with unit circulation.

> **Stage**: `03_finite_obstruction` | **Status**: `OPEN_OBLIGATION`  
> **UUID**: `da17a26b-624d-5a88-9183-1ef5a3ddf622`  
> **Parent Derivation(s)**: TFQ-0002  
> **Lean 4 Correspondence**: `ProjectionObstruction.DualWitness.ZeroGap` (`lean4/ProjectionObstruction/DualWitness/ZeroGap.lean`)  
> **Python Mechanization**: `code/python/src/po/core.py` (`solve_exact_l1_lp`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Finite sets, typed distinction steps, combinatorial coboundaries, and finite witness functionals on a declared carrier.

### 1.2 Formal Mathematical Statement
On a declared finite complex X, the quotient obstruction distance Phi_1([H]) = min_T ||H - d_0 T||_{1,w} evaluates to 2 on the triangle with H=(1,1,0) and to 1 on the unfilled 4-cycle, with exact duality gap zero.

### 1.3 Admitted Structural Imports
- **Admitted**: Finite carrier vertices, integer edge incidences, and positive rational weights.

### 1.4 Governing Obligation
State the finite obstruction signature on a declared discrete carrier with cross-language exact rational mechanization.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Exact quotient obstruction distance evaluations on finite simplicial complexes under rational arithmetic.
2. **What it does not support**: Continuous manifold limits, smooth differential forms, or infinite Hilbert spaces.
3. **The narrowest defensible claim**: On triangle and 4-cycle complexes, the exact rational quotient obstruction seminorm evaluates to 2 and 1 respectively.
4. **The next test needed**: Evaluate obstruction distance across non-planar graphs of higher chromatic index.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProjectionObstruction.DualWitness.ZeroGap`
- **Source File**: `lean4/ProjectionObstruction/DualWitness/ZeroGap.lean`

### 2.2 Primary Declarations & Theorems
- `ProjectionObstruction.DualWitness.zero_gap_identity`
- `ProjectionObstruction.DualWitness.certificate_optimality`
- `ProjectionObstruction.DualWitness.triangle_certificate_optimal`

### 2.3 Axiom Audit & Proof Tactics
All declarations evaluate under standard Lean 4 foundations (`Quot.sound`, `propext`) with zero unproven placeholders (`sorry`), zero `admit`, and zero `Classical.choice`. Proofs evaluate constructively via `omega`, `decide`, or structural induction.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/po/core.py`
- **Callable**: `solve_exact_l1_lp`

### 3.2 Algorithmic Complexity
O(|V| * |E|) simplex iterations under Bland's pivot selection rule.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Float conversion is rejected by runtime float firewalls (`require_fraction`). Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Any valid coboundary shift altering the evaluated quotient distance refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Corrupted non-exact cochain claiming zero obstruction distance.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_po_core_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_cross_language_parity.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_e2e_po000_full_lifecycle.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0002
- **Outgoing Downstream Nodes**: TFQ-0319, TFQ-0600
