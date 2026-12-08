---
id: "TFQ-0679"
code: "PO-CAQD-ERROR-BOUND"
title: "caqd-certified-tolerance-and-refinement-monotonicity"
stage: "03_finite_obstruction"
status: "DERIVED"
uuid: "d078bc56-1dfd-54d8-afb3-77d11d247d27"
parents:
  - "DER-09"
children:
  - "TFQ-0680"
ledger_rows:
  - "PO-EXT-01"
lean_module: "ProjectionObstruction.CAQD.ErrorBound"
lean_theorems:
  - "certified_tolerance_satisfaction"
  - "sumEdgeRates_le"
  - "refinement_monotonicity"
rust_oracle: "code/rust/src/po/caqd.rs"
test_tiers:
  unit: "code/rust/tests/port/po/unit.rs"
  integration: "code/rust/tests/port/po/integration.rs"
  e2e: "code/rust/tests/port/po/e2e.rs"
  mutation: "code/rust/tests/port/po/mutation.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# TFQ-0679: Caqd Certified Tolerance And Refinement Monotonicity

- **Statement** Across finite discrete time grids, certified adaptive quantum dynamics (CAQD) step error accumulation stays below declared tolerance (`certified_tolerance_satisfaction`), obeys summed edge-rate bounds (`sumEdgeRates_le`), and decreases monotonically under admissible grid refinement (`refinement_monotonicity`).

- **Holds On (Terms)** Registered term is `S0_lean_core_host` (`OWE-01`), extending `DER-09`. Holds on finite discrete time grids and exact integer/rational arithmetic over `ProjectionObstruction.CAQD.ErrorBound`.

- **Discharges / Extends** Grounds CAQD certified error tolerances cleanly in Lean 4 and feeds trajectory residual decomposition in `TFQ-0680`.

- **Counterexamples / Excluded Scope** Uncertified step budgets exceeding the summed edge-rate certificate violate tolerance satisfaction, and continuous-limit convergence outside finite discrete grids is excluded without explicit additional terms.

- **Lean / Rust / Receipt Pointers** [CAQD ErrorBound Lean](../../../fm/lean/Math/ProjectionObstruction/CAQD/ErrorBound.lean) · [Lean receipt](evidence/lean_receipts/po_caqd_error_bound_verification.json) · [Rust PO CAQD](../../../code/rust/po/caqd.rs) · [Rust PO tests](../../../code/rust/tests/port/po/unit.rs)

countermodel: Any discrete step trajectory whose summed local edge-rate estimates exceed the declared tolerance threshold fails `certified_tolerance_satisfaction`, and coarsening steps violate `refinement_monotonicity`.

obstructs: Unbounded or coarsened adaptive step partitions cannot maintain certified error tolerances without enforcing `sumEdgeRates_le` refinement monotonicity.

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `TFQ-0679` (`PO-CAQD-ERROR-BOUND`) within stage `03_finite_obstruction`.

### 1.2 Formal Mathematical Statement
Certified Adaptive Quantum Dynamics (CAQD) step error accumulation bounds and monotonic refinement certificates over finite discrete time grids. Constructively formalized in Lean 4.33.0 module ProjectionObstruction.CAQD.ErrorBound across 3 checked declaration(s): certified_tolerance_satisfaction, sumEdgeRates_le, refinement_monotonicity.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `ProjectionObstruction.CAQD.ErrorBound`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `ProjectionObstruction.CAQD.ErrorBound` (`lean4/ProjectionObstruction/CAQD/ErrorBound.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/po/caqd.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `ProjectionObstruction.CAQD.ErrorBound` (`3` checked declaration(s)) and the executable checks in `code/python/src/po/caqd.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProjectionObstruction.CAQD.ErrorBound`
- **Source File**: `lean4/ProjectionObstruction/CAQD/ErrorBound.lean`
- **Verification Receipt**: `dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_caqd_error_bound_verification.json`

### 2.2 Primary Declarations & Theorems
- `certified_tolerance_satisfaction`
- `sumEdgeRates_le`
- `refinement_monotonicity`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `ProjectionObstruction.CAQD.ErrorBound` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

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
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `ProjectionObstruction.CAQD.ErrorBound` for which the target invariant fails in `code/python/src/po/caqd.py`, or by a receipt hash mismatch in `dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_caqd_error_bound_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_po_caqd_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_cross_language_parity.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_po000_full_lifecycle.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `DER-09`
- **Downstream Children**: `TFQ-0680`
