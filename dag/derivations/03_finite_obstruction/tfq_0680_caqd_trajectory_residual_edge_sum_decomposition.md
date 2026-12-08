---
id: "TFQ-0680"
code: "PO-CAQD-LOCAL-DECOMPOSITION"
title: "caqd-trajectory-residual-edge-sum-decomposition"
stage: "03_finite_obstruction"
status: "DERIVED"
uuid: "eede0f0c-9cb9-53a3-a7cf-e39d3522e910"
parents:
  - "TFQ-0679"
children:
  - "TFQ-0681"
ledger_rows:
  - "PO-EXT-02"
lean_module: "ProjectionObstruction.CAQD.LocalDecomposition"
lean_theorems:
  - "trajectory_residual_le_edge_sum"
  - "certificate_honesty"
  - "margin_nonnegative"
rust_oracle: "code/rust/src/po/caqd.rs"
test_tiers:
  unit: "code/rust/tests/port/po/unit.rs"
  integration: "code/rust/tests/port/po/integration.rs"
  e2e: "code/rust/tests/port/po/e2e.rs"
  mutation: "code/rust/tests/port/po/mutation.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# TFQ-0680: Caqd Trajectory Residual Edge Sum Decomposition

- **Statement** Trajectory residuals in CAQD are bounded above by summed local edge defects (`trajectory_residual_le_edge_sum`), certificate margins remain non-negative (`margin_nonnegative`), and certified margins stay honest (`certificate_honesty`).

- **Holds On (Terms)** Registered term is `S0_lean_core_host` (`OWE-01`), extending `TFQ-0679`. Holds on finite discrete trajectories with exact rational/integer arithmetic in `ProjectionObstruction.CAQD.LocalDecomposition`.

- **Discharges / Extends** Decomposes global trajectory error into local edge contributions cleanly and feeds short-time linear rate analysis in `TFQ-0681`.

- **Counterexamples / Excluded Scope** Underestimating any local edge term or allowing negative slack margins breaks `certificate_honesty` and `margin_nonnegative`; continuous dynamics remain excluded.

- **Lean / Rust / Receipt Pointers** [CAQD LocalDecomposition Lean](../../../fm/lean/Math/ProjectionObstruction/CAQD/LocalDecomposition.lean) · [Lean receipt](evidence/lean_receipts/po_caqd_local_decomposition_verification.json) · [Rust PO CAQD](../../../code/rust/po/caqd.rs) · [Rust PO tests](../../../code/rust/tests/port/po/unit.rs)

countermodel: Dropping a positive local edge residual from the sum produces an optimistic upper bound that violates `trajectory_residual_le_edge_sum` (`certificate_honesty`).

obstructs: Local edge-sum certificates cannot remain sound if uncertified defect edges are omitted from the residual bound.

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `TFQ-0680` (`PO-CAQD-LOCAL-DECOMPOSITION`) within stage `03_finite_obstruction`.

### 1.2 Formal Mathematical Statement
Local edge-sum decomposition of trajectory residuals and non-negative certificate margins in Certified Adaptive Quantum Dynamics. Constructively formalized in Lean 4.33.0 module ProjectionObstruction.CAQD.LocalDecomposition across 3 checked declaration(s): trajectory_residual_le_edge_sum, certificate_honesty, margin_nonnegative.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `ProjectionObstruction.CAQD.LocalDecomposition`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `ProjectionObstruction.CAQD.LocalDecomposition` (`lean4/ProjectionObstruction/CAQD/LocalDecomposition.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/po/caqd.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `ProjectionObstruction.CAQD.LocalDecomposition` (`3` checked declaration(s)) and the executable checks in `code/python/src/po/caqd.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProjectionObstruction.CAQD.LocalDecomposition`
- **Source File**: `lean4/ProjectionObstruction/CAQD/LocalDecomposition.lean`
- **Verification Receipt**: `dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_caqd_local_decomposition_verification.json`

### 2.2 Primary Declarations & Theorems
- `trajectory_residual_le_edge_sum`
- `certificate_honesty`
- `margin_nonnegative`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `ProjectionObstruction.CAQD.LocalDecomposition` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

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
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `ProjectionObstruction.CAQD.LocalDecomposition` for which the target invariant fails in `code/python/src/po/caqd.py`, or by a receipt hash mismatch in `dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_caqd_local_decomposition_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_po_caqd_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_cross_language_parity.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_po000_full_lifecycle.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `TFQ-0679`
- **Downstream Children**: `TFQ-0681`
