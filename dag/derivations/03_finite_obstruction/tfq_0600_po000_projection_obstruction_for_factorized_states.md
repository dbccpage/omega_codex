---
id: "TFQ-0600"
code: "PGW-PO-000-MASTER-ANCHOR"
title: "po000-projection-obstruction-for-factorized-states"
stage: "03_finite_obstruction"
status: "PROVED_LEAN"
uuid: "fe3dd9fd-544b-50d3-9ce9-1bb8703fc783"
parents:
  - "TFQ-0003"
  - "TFQ-0326"
children:
  - "TFQ-0606"
  - "TFQ-0607"
  - "TFQ-0609"
  - "TFQ-0610"
  - "TFQ-0611"
  - "TFQ-0612"
  - "TFQ-0613"
ledger_rows:
  - "PO000-A1"
  - "PO000-A2"
lean_module: "ProjectionObstruction.Factorization.ProjectionFactor"
lean_theorems:
  - "ProjectionObstruction.Factorization.retract_idempotent"
  - "ProjectionObstruction.Factorization.leftover_with_still_picture"
rust_oracle: "code/rust/src/po/core_types.rs"
test_tiers:
  unit: "code/rust/tests/port/po/unit.rs"
  integration: "code/rust/tests/port/po/integration.rs"
  e2e: "code/rust/tests/port/po/e2e.rs"
  mutation: "code/rust/tests/port/po/mutation.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0600] po000-projection-obstruction-for-factorized-states

**Scope correction.** The linked Lean declarations establish the idempotence of a Boolean retraction `State → State` and exhibit a Boolean leftover invisible after projecting an ambient step. They do not formalize a density-operator product retraction, a derivative, normal velocity, or Hamiltonian flow. The broader physical statements and legacy port metadata below describe the archived source and are not consequences of this Lean module. The direct [Rust truth table](../../../code/rust/checks/checks_g09/tests/test_projection_factor_boolean.rs) checks all four Boolean states. The separate [action and projection research brief](evidence/action_projection_research/research_brief.md) records proposed connections as open questions.

> **Stage**: `03_finite_obstruction` | **Status**: `PROVED_LEAN`  
> **UUID**: `fe3dd9fd-544b-50d3-9ce9-1bb8703fc783`  
> **Parent Derivation(s)**: TFQ-0003, TFQ-0326  
> **Lean 4 Correspondence**: `ProjectionObstruction.Factorization.ProjectionFactor` (`lean4/ProjectionObstruction/Factorization/ProjectionFactor.lean`)  
> **Python Mechanization**: `code/python/src/po/core.py` (`solve_projection_obstruction`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Nonlinear quantum dynamics, factorized state manifold retractions, and projection residuals.

### 1.2 Formal Mathematical Statement
The factorized retraction Pi satisfies Pi(Pi(rho)) = Pi(rho). Projected stillness and normal velocity residuals n_e = Q_e d/dt rho_e(0) are structurally distinct.

### 1.3 Admitted Structural Imports
- **Admitted**: Tensor product states, oblique projection operators, and Jordan-Lie algebras.

### 1.4 Governing Obligation
Formalize the master projection obstruction framework for factorized state dynamics.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Idempotent factorized state retractions and non-zero normal residual generation.
2. **What it does not support**: Unrestricted linear quantum evolution without factorized state constraints.
3. **The narrowest defensible claim**: Retractions onto factorized state manifolds are idempotent and generate normal velocity residuals under Hamiltonian flow.
4. **The next test needed**: Execute full lifecycle test verifying normal residuals across 3-body cluster geometries.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProjectionObstruction.Factorization.ProjectionFactor`
- **Source File**: `lean4/ProjectionObstruction/Factorization/ProjectionFactor.lean`

### 2.2 Primary Declarations & Theorems
- `ProjectionObstruction.Factorization.retract_idempotent`
- `ProjectionObstruction.Factorization.leftover_with_still_picture`

### 2.3 Axiom Audit & Proof Tactics
All declarations evaluate under standard Lean 4 foundations (`Quot.sound`, `propext`) with zero unproven placeholders (`sorry`), zero `admit`, and zero `Classical.choice`. Proofs evaluate constructively via `omega`, `decide`, or structural induction.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/po/core.py`
- **Callable**: `solve_projection_obstruction`

### 3.2 Algorithmic Complexity
O(d^6) for two-site density matrix tensor contractions.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Float conversion is rejected by runtime float firewalls (`require_fraction`). Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Finding a factorized retraction that is not idempotent refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Non-projective state map shifting factorized states off the manifold.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_po_core_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_po_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_e2e_po000_full_lifecycle.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_float_firewall_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0003, TFQ-0326
- **Outgoing Downstream Nodes**: TFQ-0606, TFQ-0607, TFQ-0609, TFQ-0610, TFQ-0611, TFQ-0612, TFQ-0613
