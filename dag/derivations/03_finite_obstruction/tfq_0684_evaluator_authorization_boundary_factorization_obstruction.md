---
id: "TFQ-0684"
code: "PO-FACTORIZATION-EVAL-AUTH-FACTOR"
title: "evaluator-authorization-boundary-factorization-obstruction"
stage: "03_finite_obstruction"
status: "DERIVED"
uuid: "1d15c118-9e23-505c-a6eb-2ed601d3a6ed"
parents:
  - "TFQ-0683"
children:
  - "TFQ-0685"
ledger_rows:
  - "PO-EXT-06"
lean_module: "ProjectionObstruction.Factorization.EvalAuthFactor"
lean_theorems:
  - "no_joint_close_auth_split"
  - "no_joint_close_eval_split"
  - "modelA_eval_exact"
  - "modelA_auth_splits"
  - "modelA_no_joint_close"
  - "modelB_eval_splits"
  - "modelB_no_joint_close"
  - "modelC_joint_close"
  - "license_in_report_is_fiber_constant"
  - "extra_recovers_A"
rust_oracle: "code/rust/src/po/covering_edge.rs"
test_tiers:
  unit: "code/rust/tests/port/po/unit.rs"
  integration: "code/rust/tests/port/po/integration.rs"
  e2e: "code/rust/tests/port/po/e2e.rs"
  mutation: "code/rust/tests/port/po/mutation.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# TFQ-0684: Evaluator Authorization Boundary Factorization Obstruction

- **Statement** Establishes factorization obstructions between passive evaluator readouts and administrative authorization boundaries (`no_joint_close_auth_split`, `no_joint_close_eval_split`): `modelA` evaluates exactly while splitting authorization (`modelA_eval_exact`, `modelA_auth_splits`, `modelA_no_joint_close`), `modelB` splits evaluation (`modelB_eval_splits`, `modelB_no_joint_close`), and `modelC` achieves joint closure (`modelC_joint_close`) while establishing license-in-report fiber constancy (`license_in_report_is_fiber_constant`) and recovery of `modelA` via extra terms (`extra_recovers_A`).

- **Holds On (Terms)** Registered term is `S0_lean_core_host` (`OWE-01`), extending `TFQ-0683`. Holds on finite exact state/report/authorization structures in `ProjectionObstruction.Factorization.EvalAuthFactor`.

- **Discharges / Extends** Isolates why passive evaluator execution cannot substitute for administrative license/authorization checks (echoing `U0`/`U1` vs `Receipt` separation), feeding higher-cell tangent isolation in `TFQ-0685`.

- **Counterexamples / Excluded Scope** Models `modelA` (evaluation-exact, authorization-split) and `modelB` (evaluation-split) each fail joint boundary closure (`modelA_no_joint_close`, `modelB_no_joint_close`) whenever license information is absent from the report fibers.

- **Lean / Rust / Receipt Pointers** [EvalAuthFactor Lean](../../../fm/lean/Math/ProjectionObstruction/Factorization/EvalAuthFactor.lean) · [Lean receipt](evidence/lean_receipts/po_factorization_eval_auth_factor_verification.json) · [Rust PO covering edge](../../../code/rust/po/covering_edge.rs) · [Rust PO tests](../../../code/rust/tests/port/po/unit.rs)

countermodel: In `modelA` (`modelA_eval_exact`, `modelA_auth_splits`) and `modelB` (`modelB_eval_splits`), states sharing the passive report lie on opposite sides of the authorization boundary, obstructing joint closure (`modelA_no_joint_close`, `modelB_no_joint_close`).

obstructs: Passive evaluator readout reports cannot factor administrative authorization decisions without an explicit fiber-constant license term (`license_in_report_is_fiber_constant`).

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `TFQ-0684` (`PO-FACTORIZATION-EVAL-AUTH-FACTOR`) within stage `03_finite_obstruction`.

### 1.2 Formal Mathematical Statement
Separation and factorization obstruction between passive evaluator readout kernels and administrative authorization boundaries. Constructively formalized in Lean 4.33.0 module ProjectionObstruction.Factorization.EvalAuthFactor across 10 checked declaration(s): no_joint_close_auth_split, no_joint_close_eval_split, modelA_eval_exact, modelA_auth_splits, modelA_no_joint_close, modelB_eval_splits....

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `ProjectionObstruction.Factorization.EvalAuthFactor`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `ProjectionObstruction.Factorization.EvalAuthFactor` (`lean4/ProjectionObstruction/Factorization/EvalAuthFactor.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/po/covering_edge.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `ProjectionObstruction.Factorization.EvalAuthFactor` (`10` checked declaration(s)) and the executable checks in `code/python/src/po/covering_edge.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProjectionObstruction.Factorization.EvalAuthFactor`
- **Source File**: `lean4/ProjectionObstruction/Factorization/EvalAuthFactor.lean`
- **Verification Receipt**: `dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_factorization_eval_auth_factor_verification.json`

### 2.2 Primary Declarations & Theorems
- `no_joint_close_auth_split`
- `no_joint_close_eval_split`
- `modelA_eval_exact`
- `modelA_auth_splits`
- `modelA_no_joint_close`
- `modelB_eval_splits`
- `modelB_no_joint_close`
- `modelC_joint_close`
- `license_in_report_is_fiber_constant`
- `extra_recovers_A`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `ProjectionObstruction.Factorization.EvalAuthFactor` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/po/covering_edge.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `ProjectionObstruction.Factorization.EvalAuthFactor` for which the target invariant fails in `code/python/src/po/covering_edge.py`, or by a receipt hash mismatch in `dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_factorization_eval_auth_factor_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_po_covering_edge_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_cross_language_parity.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_po000_full_lifecycle.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `TFQ-0683`
- **Downstream Children**: `TFQ-0685`
