---
id: "DER-25"
code: "SLICE-X-HOLONOMY-PERIOD-FOUR-AND-STICK-THRESHOLD-CHARACTERIZATION"
title: "slice_x_holonomy_period_four_and_stick_threshold_characterizatio"
stage: "01_pregenesis"
status: "DERIVED"
uuid: "3ce8a869-7246-5f57-9425-c067ee440e2d"
parents:
  - "OWE-01"
  - "OWE-04"
  - "DER-04"
  - "DER-21"
children:
  - "DER-22"
  - "OWE-08"
  - "DER-56"
  - "DER-62"
  - "DER-63"
ledger_rows:
  - "N19"
  - "N20"
lean_module: "ProfilePreorderAndGenerator"
lean_theorems:
  - "two_step_base_returns_of_intertwines"
  - "odd_steps_not_fixed_of_intertwines"
  - "two_step_fiber_holonomy_dichotomy"
  - "period_two_iff_trivial_sheet_holonomy"
  - "no_two_step_fixed_iff_sheet_flip_holonomy"
  - "period_four_iff_no_two_step_fixed_point"
  - "period_four_iff_sheet_flip_holonomy"
  - "step4Sheet_has_sheet_flip_holonomy_and_period_four"
  - "fin4_sheet_equivariant_bijection"
  - "n1_reflResidual_eq_hamming"
  - "n2_single_sticks_mirror_collapse_but_zero_residual"
  - "n3_minimal_single_stick_reflection_witness"
rust_oracle: "code/rust/src/wdp/genesis_and_sn.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/modules.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-25: Exact Period-4 Two-Sheet Holonomy Characterization and Minimal n = 3 Reflection-Residual Carrier Threshold (N19-N20)

- **Statement** Any base-intertwining lift `step : Bool x Bool -> Bool x Bool` has exact period 4 everywhere iff it has no 2-step fixed points iff its 2-step fiber holonomy flips the hidden sheet everywhere (`period_four_iff_sheet_flip_holonomy`), whereas period 2 occurs iff 2-step sheet holonomy is trivial (`period_two_iff_trivial_sheet_holonomy`). On `n`-slot binary stick reflection, `n = 1` has no mirror collapse (`n1_reflResidual_eq_hamming`), `n = 2` collapses all 1-stick pairs (`n2_single_sticks_mirror_collapse_but_zero_residual`), and `n = 3` (`Stick3`) is the exact minimal carrier exhibiting both mirror collapse and positive reflection residual (`n3_minimal_single_stick_reflection_witness`).

- **Holds On (Terms)** Registered terms are `S0_lean_core_host`, `M2_indexed_context_family`, and `M3_step_history_dynamics` (`OWE-01`, `OWE-04`), extending `DER-04` and `DER-21`. Minimality claim (`n = 3`): task = exhibit two distinct 1-stick pairs with `reflResidual = 0` and `reflResidual > 0` respectively; comparison class = `n`-slot `Stick_n` binary arrays modulo index reversal; cost measure = carrier slot count `n` (`n >= 3`).

- **Discharges / Extends** Replaces arbitrary `n = 10` stick choices in `DER-22` with the exact minimal threshold `n = 3` and gives the complete iff classification of period-2 vs period-4 lifts on `Bool x Bool` (`fin4_sheet_equivariant_bijection`). Feeds `DER-22` and `OWE-08`.

- **Counterexamples / Excluded Scope** For `n = 1` no distinct 1-stick mirror pair exists; for `n = 2`, `stickLeft` and `stickRight` have `reflResidual2 = 0` with no non-collapsing 1-stick pair remaining. Selecting period-4 sheet-flip over period-2 trivial lift remains open (`OWE-08`).

- **Lean / Rust / Receipt Pointers** [ProfilePreorderAndGenerator Lean](../../../fm/lean/AnomalonCosmos/ProfilePreorderAndGenerator.lean) · [Lean receipt](evidence/lean_receipts/profile_preorder_and_generator_verification.json) · [Rust WDP module](../../../code/rust/wdp/genesis_and_sn.rs) · [Rust WDP tests](../../../code/rust/tests/port/wdp/modules.rs)

countermodel: On `Stick2` (`n = 2`), any pair of distinct 1-stick configurations is a mirror image with `reflResidual2 = 0`, leaving zero witness pairs with positive reflection residual (`n2_single_sticks_mirror_collapse_but_zero_residual`).

obstructs: Binary carriers with fewer than `3` slots cannot simultaneously exhibit mirror collapse and positive reflection residual on 1-stick configurations.

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-25` (`SLICE-X-HOLONOMY-PERIOD-FOUR-AND-STICK-THRESHOLD-CHARACTERIZATION`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
For any base-intertwining lift step : Bool x Bool -> Bool x Bool satisfying IntertwinesCounterpart step ((step s).1 = counterpart s.1), two steps restore the visible base coordinate (two_step_base_returns_of_intertwines), odd steps have no fixed points (odd_steps_not_fixed_of_intertwines), and the 2-step map at every state s either fixes s or flips the hidden sheet to (s.1, counterpart s.2) (two_step_fiber_holonomy_dichotomy). Consequently, step has period 2 everywhere iff its 2-step sheet holonomy is trivial everywhere (period_two_iff_trivial_sheet_holonomy), and step has exact period 4 everywhere iff it has no 2-step fixed points (period_four_iff_no_two_step_fixed_point) iff its 2-step fiber holonomy flips the hidden sheet everywhere (period_four_iff_sheet_flip_holonomy, no_two_step_fixed_iff_sheet_flip_holonomy). The canonical sheet-coupled lift step4Sheet satisfies sheet-flip holonomy and period 4 (step4Sheet_has_sheet_flip_holonomy_and_period_four) and is equivariantly isomorphic to (Fin 4, step4, proj2) via fin4ToSheet and sheetToFin4 (fin4_sheet_equivariant_bijection). For n-slot binary stick reflection (N19), n = 1 has reflResidual1 = hamming1 with no mirror collapse (n1_reflResidual_eq_hamming), n = 2 exhibits 1-stick mirror collapse (hamming2 = 2, reflResidual2 = 0) but zero reflection residual on all 1-stick pairs (n2_single_sticks_mirror_collapse_but_zero_residual), and n = 3 (Stick3) is the minimal carrier threshold where 1-stick configurations simultaneously exhibit mirror collapse (reflResidual3 stick3Left stick3Right = 0 at hamming3 = 2) and positive reflection residual (reflResidual3 stick3Left stick3Mid = 2 at hamming3 = 2, n3_minimal_single_stick_reflection_witness).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `M2_indexed_context_family`, `M3_step_history_dynamics`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `ProfilePreorderAndGenerator`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `ProfilePreorderAndGenerator` (`fm/lean/Studies/ProfilePreorderAndGenerator.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/genesis_and_sn.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `ProfilePreorderAndGenerator` (`12` checked declaration(s)) and the executable checks in `code/python/src/wdp/genesis_and_sn.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProfilePreorderAndGenerator`
- **Source File**: `fm/lean/Studies/ProfilePreorderAndGenerator.lean`
- **Verification Receipt**: `dag/derivations/01_pregenesis/evidence/lean_receipts/profile_preorder_and_generator_verification.json`

### 2.2 Primary Declarations & Theorems
- `two_step_base_returns_of_intertwines`
- `odd_steps_not_fixed_of_intertwines`
- `two_step_fiber_holonomy_dichotomy`
- `period_two_iff_trivial_sheet_holonomy`
- `no_two_step_fixed_iff_sheet_flip_holonomy`
- `period_four_iff_no_two_step_fixed_point`
- `period_four_iff_sheet_flip_holonomy`
- `step4Sheet_has_sheet_flip_holonomy_and_period_four`
- `fin4_sheet_equivariant_bijection`
- `n1_reflResidual_eq_hamming`
- `n2_single_sticks_mirror_collapse_but_zero_residual`
- `n3_minimal_single_stick_reflection_witness`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `ProfilePreorderAndGenerator` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/genesis_and_sn.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `ProfilePreorderAndGenerator` for which the target invariant fails in `code/python/src/wdp/genesis_and_sn.py`, or by a receipt hash mismatch in `dag/derivations/01_pregenesis/evidence/lean_receipts/profile_preorder_and_generator_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_genesis_and_sn_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-04`, `DER-04`, `DER-21`
- **Downstream Children**: `DER-22`, `OWE-08`, `DER-56`, `DER-62`, `DER-63`
