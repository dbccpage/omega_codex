---
id: "TFQ-0682"
code: "PO-CURVATURE-REGGE-BIANCHI"
title: "discrete-regge-bianchi-identity-and-flat-system"
stage: "03_finite_obstruction"
status: "DERIVED"
uuid: "0e52d84b-c1e6-5922-aebd-f80b0122ee75"
parents:
  - "TFQ-0681"
children:
  - "TFQ-0683"
ledger_rows:
  - "PO-EXT-04"
lean_module: "ProjectionObstruction.Curvature.ReggeBianchi"
lean_theorems:
  - "regge_bianchi_identity_unconditional"
  - "regge_bianchi_flat_system"
rust_oracle: "code/rust/src/po/relational_spacetime.rs"
test_tiers:
  unit: "code/rust/tests/port/po/unit.rs"
  integration: "code/rust/tests/port/po/integration.rs"
  e2e: "code/rust/tests/port/po/e2e.rs"
  mutation: "code/rust/tests/port/po/mutation.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# TFQ-0682: Discrete Regge Bianchi Identity And Flat System

- **Statement** On finite simplicial complexes, discrete Regge deficit angles satisfy the unconditional conservation identity (`regge_bianchi_identity_unconditional`) and characterize flat hinge configurations (`regge_bianchi_flat_system`).

- **Holds On (Terms)** Registered term is `S0_lean_core_host` (`OWE-01`), extending `TFQ-0681`. Holds unconditionally on finite simplicial complexes with exact arithmetic in `ProjectionObstruction.Curvature.ReggeBianchi`.

- **Discharges / Extends** Establishes exact discrete conservation without continuum approximations and feeds non-abelian `SU(2)` plaquette holonomy in `TFQ-0683`.

- **Counterexamples / Excluded Scope** Individual flat hinges alone do not force global flatness if nonzero deficit cycles exist elsewhere on the complex; smooth continuum Einstein/Regge limits remain outside scope.

- **Lean / Rust / Receipt Pointers** [ReggeBianchi Lean](../../../fm/lean/Math/ProjectionObstruction/Curvature/ReggeBianchi.lean) · [Lean receipt](evidence/lean_receipts/po_curvature_regge_bianchi_verification.json) · [Rust PO relational spacetime](../../../code/rust/po/relational_spacetime.rs) · [Rust PO tests](../../../code/rust/tests/port/po/unit.rs)

countermodel: A configuration with zero deficit on a single selected hinge while adjacent hinges carry balancing nonzero deficits satisfies local hinge flatness without satisfying `regge_bianchi_flat_system`.

obstructs: Local flatness at a proper subset of hinges cannot substitute for global system flatness under discrete Bianchi conservation.

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `TFQ-0682` (`PO-CURVATURE-REGGE-BIANCHI`) within stage `03_finite_obstruction`.

### 1.2 Formal Mathematical Statement
Unconditional discrete Regge-Bianchi conservation identity and flat hinge system characterization on finite simplicial complexes. Constructively formalized in Lean 4.33.0 module ProjectionObstruction.Curvature.ReggeBianchi across 2 checked declaration(s): regge_bianchi_identity_unconditional, regge_bianchi_flat_system.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `ProjectionObstruction.Curvature.ReggeBianchi`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `ProjectionObstruction.Curvature.ReggeBianchi` (`lean4/ProjectionObstruction/Curvature/ReggeBianchi.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/po/relational_spacetime.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `ProjectionObstruction.Curvature.ReggeBianchi` (`2` checked declaration(s)) and the executable checks in `code/python/src/po/relational_spacetime.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProjectionObstruction.Curvature.ReggeBianchi`
- **Source File**: `lean4/ProjectionObstruction/Curvature/ReggeBianchi.lean`
- **Verification Receipt**: `dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_curvature_regge_bianchi_verification.json`

### 2.2 Primary Declarations & Theorems
- `regge_bianchi_identity_unconditional`
- `regge_bianchi_flat_system`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `ProjectionObstruction.Curvature.ReggeBianchi` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/po/relational_spacetime.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `ProjectionObstruction.Curvature.ReggeBianchi` for which the target invariant fails in `code/python/src/po/relational_spacetime.py`, or by a receipt hash mismatch in `dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_curvature_regge_bianchi_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_po_relational_spacetime_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_cross_language_parity.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_po000_full_lifecycle.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `TFQ-0681`
- **Downstream Children**: `TFQ-0683`
