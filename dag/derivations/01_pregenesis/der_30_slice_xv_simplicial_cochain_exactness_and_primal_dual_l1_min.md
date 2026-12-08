---
id: "DER-30"
code: "SLICE-XV-SIMPLICIAL-COCHAIN-EXACTNESS-AND-PRIMAL-DUAL-L1-MIN"
title: "slice_xv_simplicial_cochain_exactness_and_primal_dual_l1_min"
stage: "01_pregenesis"
status: "DERIVED"
uuid: "3f9148b1-6cbb-59c6-a051-1c8eaf26d9e4"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-13"
children:
  - "OWE-10"
  - "IMG-01"
  - "DER-47"
  - "DER-50"
  - "DER-51"
  - "DER-53"
  - "DER-55"
  - "DER-56"
ledger_rows:
  - "N26"
  - "N27"
  - "N28"
  - "N30"
  - "OQ-02"
  - "RT-04"
lean_module: "LocalGlobalObstruction"
lean_theorems:
  - "triangle_f2_exact_iff"
  - "triangle_int_exact_iff"
  - "tet_int_exact_iff"
  - "d1SignedCycInt_residual_invariant"
  - "triangle_l1_weak_duality_bound"
  - "triangle_l1_strong_duality_attained"
rust_oracle: "code/rust/src/wdp/obstruction.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/chapters.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-30: Triangle and Tetrahedron Simplicial Cochain Exactness (ker d1 = im d0 on Δ², ker d2 = im d1 on Δ³) and Primal-Dual L1 Minimum Defect Theorem

- **Statement** Establishes exactness of the simplicial cochain complexes on `Delta^2` over `F2` and `Z` (`ker d1 = im d0` via rooted primitives `primTriangleF2` and `primTriangleInt`: `triangle_f2_exact_iff`, `triangle_int_exact_iff`) and on `Delta^3` over `Z` (`ker d2 = im d1` via `primTet1Int`: `tet_int_exact_iff`). For primal-dual L1 minimization on `Delta^2`, `d1SignedCycInt` is invariant under all `C^0` coboundary shifts (`d1SignedCycInt_residual_invariant`), `|d1 h| <= ||h - d0 c||_1` for every `c in C^0` (`triangle_l1_weak_duality_bound`), and `c* = primTriangleInt h` attains zero duality gap `||h - d0 c*||_1 = |d1 h|` (`triangle_l1_strong_duality_attained`).

- **Holds On (Terms)** Registered terms are `S0_lean_core_host`, `M1_carrier_multiplicity`, and `S5_additive_cost_target` (`OWE-01`, `OWE-03`, `OWE-04`), extending `DER-13`. Bound: task = minimize residual L1 mass `||h - d0 c||_1` of a 1-cochain `h` on `Delta^2`; comparison class = all integer 0-cochains `c : C^0(Delta^2; Z)`; cost measure = L1 edge residual sum `||h - d0 c||_1 >= |d1 h|`.

- **Discharges / Extends** Demonstrates constructively why `C^0` gauges eliminate exact 1-cochains (`d1 h = 0`) and leave an irreducible topological obstruction `|d1 h|` whenever `h in C^1 \ im(d0)`, characterizing exactness and primal-dual L1 optimality simultaneously and narrowing `OWE-10`.

- **Counterexamples / Excluded Scope** Any 1-cochain with `d1 h ≠ 0` (such as `(1, 0, 0)` or `(1, 1, 1)` on `Delta^2`) fails `h in im(d0)` and leaves residual L1 norm at least `|d1 h| > 0` under every `C^0` gauge `c`. Extension beyond `Delta^2` and `Delta^3` to general weighted cellular complexes requires separate `03_finite_obstruction` / `OWE-10` terms.

- **Lean / Rust / Receipt Pointers** [LocalGlobalObstruction Lean](../../../fm/lean/Math/Algebra/LocalGlobalObstruction.lean) · [Lean receipt](evidence/lean_receipts/local_global_obstruction_verification.json) · [Rust obstruction module](../../../code/rust/wdp/obstruction.rs) · [Rust question-preserving encoding tests](../../../code/rust/wdp/tests/test_question_preserving_encoding.rs) · [Rust WDP chapter tests](../../../code/rust/tests/port/wdp/chapters.rs)

countermodel: Any 1-cochain `h` on `Delta^2` with `d1 h != 0` (such as vortex `(1, 1, 1)` with `d1 h = 3`) satisfies `||h - d0 c||_1 >= |d1 h| > 0` for every 0-cochain `c in C^0` (`triangle_l1_weak_duality_bound`), and unanchored `C^0` gauges alone fail shift-sensitive tasks (`test_question_preserving_encoding.rs`).

obstructs: Pure `C^0` gauge shifts cannot cancel non-exact `C^1` defects (`d1 h != 0`), requiring explicit `C^1`+ cochain/curvature tracking once circulation is nonzero.

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-30` (`SLICE-XV-SIMPLICIAL-COCHAIN-EXACTNESS-AND-PRIMAL-DUAL-L1-MIN`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
Establishes exactness of the simplicial cochain complexes on the 2-simplex Delta^2 over F2 and Z (ker d1 = im d0 via explicit rooted primitives primTriangleF2 and primTriangleInt in triangle_f2_exact_iff and triangle_int_exact_iff) and on the 3-simplex tetrahedron Delta^3 over Z (ker d2 = im d1 via primTet1Int in tet_int_exact_iff), and establishes the primal-dual L1 minimum defect theorem on Delta^2 showing that d1SignedCycInt is gauge-invariant across all 0-cochain shifts (d1SignedCycInt_residual_invariant), |d1 h| lower-bounds ||h - d0 c||_1 for every c in C^0 (triangle_l1_weak_duality_bound), and c* = primTriangleInt h attains ||h - d0 c*||_1 = |d1 h| with zero duality gap (triangle_l1_strong_duality_attained), narrowing OWE-10 and grounding IMG-01.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `M1_carrier_multiplicity`, `S5_additive_cost_target`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `LocalGlobalObstruction`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `LocalGlobalObstruction` (`fm/lean/Math/Algebra/LocalGlobalObstruction.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/obstruction.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `LocalGlobalObstruction` (`6` checked declaration(s)) and the executable checks in `code/python/src/wdp/obstruction.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `LocalGlobalObstruction`
- **Source File**: `fm/lean/Math/Algebra/LocalGlobalObstruction.lean`
- **Verification Receipt**: `dag/derivations/01_pregenesis/evidence/lean_receipts/local_global_obstruction_verification.json`

### 2.2 Primary Declarations & Theorems
- `triangle_f2_exact_iff`
- `triangle_int_exact_iff`
- `tet_int_exact_iff`
- `d1SignedCycInt_residual_invariant`
- `triangle_l1_weak_duality_bound`
- `triangle_l1_strong_duality_attained`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `LocalGlobalObstruction` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/obstruction.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `LocalGlobalObstruction` for which the target invariant fails in `code/python/src/wdp/obstruction.py`, or by a receipt hash mismatch in `dag/derivations/01_pregenesis/evidence/lean_receipts/local_global_obstruction_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_obstruction_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-04`, `DER-13`
- **Downstream Children**: `OWE-10`, `IMG-01`, `DER-47`, `DER-50`, `DER-51`, `DER-53`, `DER-55`, `DER-56`
