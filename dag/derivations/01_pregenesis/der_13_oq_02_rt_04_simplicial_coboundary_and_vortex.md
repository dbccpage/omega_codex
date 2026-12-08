---
id: "DER-13"
code: "OQ-02-RT-04-SIMPLICIAL-COBOUNDARY-AND-VORTEX"
title: "oq_02_rt_04_simplicial_coboundary_and_vortex"
stage: "01_pregenesis"
status: "DERIVED"
uuid: "43cb432b-7ec0-5e95-80c7-48e692245b6c"
parents:
  - "OWE-01"
  - "OWE-04"
  - "OWE-03"
  - "DER-02"
  - "DER-05"
children:
  - "DER-14"
  - "DER-15"
  - "IMG-01"
  - "IMG-03"
  - "DER-27"
  - "DER-30"
  - "DER-37"
  - "DER-38"
  - "DER-42"
  - "DER-47"
  - "DER-48"
  - "DER-51"
  - "DER-53"
  - "DER-54"
  - "DER-55"
ledger_rows:
  - "N27"
  - "N28"
  - "N29"
  - "N30"
  - "N31"
  - "OQ-02"
  - "RT-04"
lean_module: "LocalGlobalObstruction"
lean_theorems:
  - "oq02_unsigned_f2_complex_holds"
  - "oq02_unsigned_int_complex_fails"
  - "oq02_signed_cyc_int_complex_holds"
  - "oq02_signed_flip_int_complex_fails"
  - "oq02_vortex_not_in_im_d0"
  - "oq02_vortex_l1_defect_pos"
  - "rt04_cyclic_to_simplicial_intertwines"
  - "boundary_cancellation_tet_signed"
  - "boundary_cancellation_tet_unsigned_fails"
rust_oracle: "code/rust/src/wdp/obstruction.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/chapters.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-13: F2 vs Z Triangle/Tetrahedron Coboundary d^2 = 0, Orientation Intertwiner, and Vortex Defect (OQ-02 / RT-04)

- **Statement** On the 3-cycle and tetrahedron, `d^2 = 0` holds mod 2 unsigned (`oq02_unsigned_f2_complex_holds`) and over `Z` with cyclic alternating orientation (`oq02_signed_cyc_int_complex_holds`, `boundary_cancellation_tet_signed`), whereas unsigned `Z` (`oq02_unsigned_int_complex_fails`) and flipped orientation (`oq02_signed_flip_int_complex_fails`) fail `d^2 = 0`. A non-exact 1-cochain vortex (`oq02_vortex_not_in_im_d0`) has positive L1 defect (`oq02_vortex_l1_defect_pos`), and cyclic-to-simplicial translation intertwines coboundaries (`rt04_cyclic_to_simplicial_intertwines`).

- **Holds On (Terms)** Registered terms are `S0_lean_core_host`, `S5_additive_cost_target`, `M2_indexed_context_family` (`OWE-01`, `OWE-03`, `OWE-04`), extending `DER-02` and `DER-05`. Holds on finite 2- and 3-simplicial complexes with declared `F2` or `Z` coefficients and cyclic orientations.

- **Discharges / Extends** Resolves `OQ-02` and `RT-04`, supplies the exact `C^0 -> C^1` coboundary failure witness (`oq02_vortex_not_in_im_d0`) showing why `C^0` scalar gauges cannot absorb circulating 1-cochain defects, and feeds `DER-14`, `DER-15`, `DER-27`, `DER-30`. (See also unanchored `C^0` state `[0,0,0]`/`[1,1,1]` collision under `Task::ValueAtZero` in `test_question_preserving_encoding.rs`.)

- **Counterexamples / Excluded Scope** Unsigned integer boundaries fail `d^2 = 0` (`2 != 0`); flipped edge signs fail alternating cancellation; and a `C^0`-only scalar model fails both on unanchored constant shift (`[0,0,0]` vs `[1,1,1]`) and on any `C^1` vortex (`oq02_vortex_not_in_im_d0`), forcing a lift to `C^1`+ cochains.

- **Lean / Rust / Receipt Pointers** [LocalGlobalObstruction Lean](../../../fm/lean/Math/Algebra/LocalGlobalObstruction.lean) · [Lean receipt](evidence/lean_receipts/local_global_obstruction_verification.json) · [Rust obstruction module](../../../code/rust/wdp/obstruction.rs) · [Rust question-preserving encoding tests](../../../code/rust/wdp/tests/test_question_preserving_encoding.rs) · [Rust WDP chapter tests](../../../code/rust/tests/port/wdp/chapters.rs)

countermodel: The vortex 1-cochain `(1, 1, 1)` on the oriented 3-cycle has nonzero circulation `3` and lies outside `im(d^0)` (`oq02_vortex_not_in_im_d0`); independently, unanchored `C^0` states `[0, 0, 0]` and `[1, 1, 1]` collide on edge differences `d^0` while diverging under `Task::ValueAtZero` (`test_question_preserving_encoding.rs`).

obstructs: A `C^0`-only gauge model without anchored readout or `C^1`+ cochains cannot separate shift-colliding states or resolve non-exact circulating edge defects.

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-13` (`OQ-02-RT-04-SIMPLICIAL-COBOUNDARY-AND-VORTEX`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
On a 3-cycle and 4-simplex (tetrahedron), unsigned incidence satisfies d^2 = 0 over F2 but fails over Z; signed orientation satisfies d1 o d0 = 0 and d2 o d1 = 0 over Z; cyclic edge orientation intertwines with simplicial boundary signs via diag(1, 1, -1); the unit vortex 1-cochain has non-zero curl d1(w_vortex) = 1 and minimum L1 coboundary defect >= 1.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `M1_carrier_multiplicity`, `S5_additive_cost_target`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `LocalGlobalObstruction`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `LocalGlobalObstruction` (`fm/lean/Math/Algebra/LocalGlobalObstruction.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/obstruction.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `LocalGlobalObstruction` (`9` checked declaration(s)) and the executable checks in `code/python/src/wdp/obstruction.py` within the declared finite discrete model.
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
- `oq02_unsigned_f2_complex_holds`
- `oq02_unsigned_int_complex_fails`
- `oq02_signed_cyc_int_complex_holds`
- `oq02_signed_flip_int_complex_fails`
- `oq02_vortex_not_in_im_d0`
- `oq02_vortex_l1_defect_pos`
- `rt04_cyclic_to_simplicial_intertwines`
- `boundary_cancellation_tet_signed`
- `boundary_cancellation_tet_unsigned_fails`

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
- **Upstream Parents**: `OWE-01`, `OWE-04`, `OWE-03`, `DER-02`, `DER-05`
- **Downstream Children**: `DER-14`, `DER-15`, `IMG-01`, `IMG-03`, `DER-27`, `DER-30`, `DER-37`, `DER-38`, `DER-42`, `DER-47`, `DER-48`, `DER-51`, `DER-53`, `DER-54`, `DER-55`
