---
id: "TFQ-0681"
code: "PO-CAQD-SHORT-TIME-RATE"
title: "caqd-single-step-and-leading-linear-short-time-rate"
stage: "03_finite_obstruction"
status: "DERIVED"
uuid: "94c7741f-f122-5c1a-93a9-ea985bf14953"
parents:
  - "TFQ-0680"
children:
  - "TFQ-0682"
ledger_rows:
  - "PO-EXT-03"
lean_module: "ProjectionObstruction.CAQD.ShortTimeRate"
lean_theorems:
  - "single_step_rate"
  - "sumEdgeRates_eq"
  - "leading_linear_rate_matches_defect_sum"
rust_oracle: "code/rust/src/po/caqd.rs"
test_tiers:
  unit: "code/rust/tests/port/po/unit.rs"
  integration: "code/rust/tests/port/po/integration.rs"
  e2e: "code/rust/tests/port/po/e2e.rs"
  mutation: "code/rust/tests/port/po/mutation.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# TFQ-0681: Caqd Single Step And Leading Linear Short Time Rate

- **Statement** Single-step trajectory residuals obey `single_step_rate` with edge-rate equality (`sumEdgeRates_eq`), and the leading short-time error rate matches the summed local edge defect rates (`leading_linear_rate_matches_defect_sum`).

- **Holds On (Terms)** Registered term is `S0_lean_core_host` (`OWE-01`), extending `TFQ-0680`. Holds on finite discrete single-step transitions over exact rational arithmetic in `ProjectionObstruction.CAQD.ShortTimeRate`.

- **Discharges / Extends** Pins exact linear short-time scaling to local defect sums (`TFQ-0680`) and connects to simplicial Bianchi curvature structure in `TFQ-0682`.

- **Counterexamples / Excluded Scope** Non-linear long-time remainder terms and steps missing local defect normalization fail linear rate matching; asymptotic continuum limits lie outside this finite node.

- **Lean / Rust / Receipt Pointers** [CAQD ShortTimeRate Lean](../../../fm/lean/Math/ProjectionObstruction/CAQD/ShortTimeRate.lean) · [Lean receipt](evidence/lean_receipts/po_caqd_short_time_rate_verification.json) · [Rust PO CAQD](../../../code/rust/po/caqd.rs) · [Rust PO tests](../../../code/rust/tests/port/po/unit.rs)

countermodel: A step sequence omitting nonzero edge-rate defects fails `leading_linear_rate_matches_defect_sum` even when average endpoint states agree.

obstructs: Short-time linear error estimates cannot ignore local edge defect rates along the single-step decomposition.

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `TFQ-0681` (`PO-CAQD-SHORT-TIME-RATE`) within stage `03_finite_obstruction`.

### 1.2 Formal Mathematical Statement
Short-time linear rate alignment between single-step trajectory residuals and summed local edge defect rates. Constructively formalized in Lean 4.33.0 module ProjectionObstruction.CAQD.ShortTimeRate across 3 checked declaration(s): single_step_rate, sumEdgeRates_eq, leading_linear_rate_matches_defect_sum.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `ProjectionObstruction.CAQD.ShortTimeRate`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `ProjectionObstruction.CAQD.ShortTimeRate` (`lean4/ProjectionObstruction/CAQD/ShortTimeRate.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/po/caqd.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `ProjectionObstruction.CAQD.ShortTimeRate` (`3` checked declaration(s)) and the executable checks in `code/python/src/po/caqd.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProjectionObstruction.CAQD.ShortTimeRate`
- **Source File**: `lean4/ProjectionObstruction/CAQD/ShortTimeRate.lean`
- **Verification Receipt**: `dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_caqd_short_time_rate_verification.json`

### 2.2 Primary Declarations & Theorems
- `single_step_rate`
- `sumEdgeRates_eq`
- `leading_linear_rate_matches_defect_sum`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `ProjectionObstruction.CAQD.ShortTimeRate` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/po/caqd.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `ProjectionObstruction.CAQD.ShortTimeRate` for which the target invariant fails in `code/python/src/po/caqd.py`, or by a receipt hash mismatch in `dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_caqd_short_time_rate_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_po_caqd_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_cross_language_parity.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_po000_full_lifecycle.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `TFQ-0680`
- **Downstream Children**: `TFQ-0682`
