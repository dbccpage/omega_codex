---
id: "DER-54"
code: "WDP-FINITE-WINDOW-OBSTRUCTION-AND-DIAGNOSTIC-TRICHOTOMY"
title: "wdp_finite_window_obstruction_and_diagnostic_trichotomy"
stage: "06_wdp"
status: "DERIVED"
uuid: "ae7b3a96-6d39-5490-bbf2-958bdb1acea3"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-13"
  - "DER-38"
  - "DER-51"
children:
  - "DER-73"
ledger_rows:
  - "N26"
  - "N27"
  - "N28"
  - "N29"
  - "N30"
  - "OQ-02"
lean_module: "WitnessedDifference.FiniteWindowObstruction"
lean_theorems:
  - "add_zero"
  - "neg_add"
  - "closure_repair_invariant"
  - "exact_implies_closed"
  - "exact_not_active"
  - "sector_trichotomy"
  - "active_closure_survives_every_repair"
  - "kappa_descends_iff"
  - "kappa_mk"
  - "kappa_eq_zero_iff"
  - "kappa_not_defined_instance"
  - "representatives_disagree_instance"
  - "isPhi_shift"
  - "isPhi_unique"
  - "isPhi_zero_iff"
  - "isPhi_nonneg"
  - "diag_unique"
  - "diag_eq_exact_iff"
  - "diag_eq_closed_iff"
  - "diag_eq_active_iff"
  - "ne_zero_iff_pos"
  - "ratio_class"
  - "tri_phi"
  - "tri_gamma2"
rust_oracle: "code/rust/src/wdp/discrete_gauge_and_topology.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/cochains_obstruction.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-54: Abstract Cochain Window Trichotomy, Degree-1 Quotient Descent iff d1 o d0 = 0, and Three-Class Diagnostic Classifier

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-54` (`WDP-FINITE-WINDOW-OBSTRUCTION-AND-DIAGNOSTIC-TRICHOTOMY`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
In fm/lean/Math/WitnessedDifference/FiniteWindowObstruction.lean, constructs the Classical.choice-free Lean-core port of CochainWindow and WdpDegree1Window: establishes repair invariance of closure, exactness-implies-closure, constructive three-sector trichotomy (Exact, ActiveClosureFailure, ClosedResidual), and survival of active closure failure across all 0-cochain repairs (add_zero, neg_add, closure_repair_invariant, exact_implies_closed, exact_not_active, sector_trichotomy, active_closure_survives_every_repair), characterizes degree-1 quotient descent of d1 to Q1Int iff forall a, d1 (d0 a) = 0 with explicit countermodels when d1 o d0 != 0 (kappa_descends_iff, kappa_mk, kappa_eq_zero_iff, kappa_not_defined_instance, representatives_disagree_instance), verifies quotient-defect IsPhi shift invariance, uniqueness, zero-characterization, and nonnegativity (isPhi_shift, isPhi_unique, isPhi_zero_iff, isPhi_nonneg), and establishes unique three-class diagnostic classification Diag from (phi, gam) together with the filled-triangle witness Phi1 = 2, Gamma2 = 2 (diag_unique, diag_eq_exact_iff, diag_eq_closed_iff, diag_eq_active_iff, ne_zero_iff_pos, ratio_class, tri_phi, tri_gamma2).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S5_additive_cost_target`, `M1_carrier_multiplicity`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.FiniteWindowObstruction`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.FiniteWindowObstruction` (`fm/lean/Math/WitnessedDifference/FiniteWindowObstruction.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/discrete_gauge_and_topology.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.FiniteWindowObstruction` (`24` checked declaration(s)) and the executable checks in `code/python/src/wdp/discrete_gauge_and_topology.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.FiniteWindowObstruction`
- **Source File**: `fm/lean/Math/WitnessedDifference/FiniteWindowObstruction.lean`
- **Verification Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_finite_window_obstruction_verification.json`

### 2.2 Primary Declarations & Theorems
- `add_zero`
- `neg_add`
- `closure_repair_invariant`
- `exact_implies_closed`
- `exact_not_active`
- `sector_trichotomy`
- `active_closure_survives_every_repair`
- `kappa_descends_iff`
- `kappa_mk`
- `kappa_eq_zero_iff`
- `kappa_not_defined_instance`
- `representatives_disagree_instance`
- `isPhi_shift`
- `isPhi_unique`
- `isPhi_zero_iff`
- `isPhi_nonneg`
- `diag_unique`
- `diag_eq_exact_iff`
- `diag_eq_closed_iff`
- `diag_eq_active_iff`
- `ne_zero_iff_pos`
- `ratio_class`
- `tri_phi`
- `tri_gamma2`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.FiniteWindowObstruction` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/discrete_gauge_and_topology.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.FiniteWindowObstruction` for which the target invariant fails in `code/python/src/wdp/discrete_gauge_and_topology.py`, or by a receipt hash mismatch in `dag/derivations/06_wdp/evidence/lean_receipts/wdp_finite_window_obstruction_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_discrete_gauge_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-04`, `DER-13`, `DER-38`, `DER-51`
- **Downstream Children**: `DER-73`
