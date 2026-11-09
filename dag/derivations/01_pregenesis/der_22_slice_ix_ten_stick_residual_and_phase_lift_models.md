---
id: "DER-22"
code: "SLICE-IX-TEN-STICK-RESIDUAL-AND-PHASE-LIFT-MODELS"
title: "slice_ix_ten_stick_residual_and_phase_lift_models"
stage: "01_pregenesis"
status: "DERIVED"
uuid: "5b7522e0-8b79-5139-94dc-5506fba7b09d"
parents:
  - "OWE-01"
  - "OWE-04"
  - "OWE-08"
  - "DER-04"
  - "DER-21"
  - "DER-25"
children:
  - "DER-49"
ledger_rows:
  - "N19"
  - "N20"
lean_module: "ProfilePreorderAndGenerator"
lean_theorems:
  - "reflectIndex10_involutive"
  - "reflect10_involutive"
  - "stickLeft_reflect_eq_stickRight"
  - "stickLeft_stickRight_raw_vs_reflResidual"
  - "stickLeft_stickMid_reflResidual_pos"
  - "proj2_intertwines_counterpart"
  - "step4_two_projects_to_id_but_flips_sheet"
  - "step4_period_four"
  - "trivial_two_step_lift_also_intertwines"
python_oracle: "scripts/profile_preorder_and_generator_models.py"
test_tiers:
  unit: "code/python/tests/unit/test_genesis_and_sn_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py"
  mutation: "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-22: Conditional Ten-Stick Reflection Residual and Four-Step vs. Two-Step Phase Lift Models (N19-N20)

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-22` (`SLICE-IX-TEN-STICK-RESIDUAL-AND-PHASE-LIFT-MODELS`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
DERIVED_CONDITIONALLY: Under the supplied 10-slot carrier Stick10 = Fin 10 -> Bool, spatial index reversal reflectIndex10(i) = 9 - i, configuration reversal reflect10, Hamming distance hamming10, and reflection-quotient residual reflResidual10(s, t) = min(hamming10 s t, hamming10 s (reflect10 t)), the 1-stick indicator configurations stickLeft (i = 0) and stickRight (i = 9) satisfy reflect10 stickLeft = stickRight, raw Hamming distance 2, and reflection residual 0 (stickLeft_stickRight_raw_vs_reflResidual), whereas stickLeft and stickMid (i = 1) have positive reflection residual 2 (stickLeft_stickMid_reflResidual_pos). Under the supplied 4-state carrier Fin 4 with cyclic step4 and parity readout proj2 : Fin 4 -> Bool, proj2 intertwines step4 with counterpart (proj2_intertwines_counterpart), step4 has exact period 4 (step4_period_four), and two steps project to identity on Bool while flipping the hidden sheet (step4_two_projects_to_id_but_flips_sheet); however, trivial_two_step_lift_also_intertwines shows on Bool x Bool via step4Triv that a 2-step lift also intertwines counterpart. Together with the exact two-sheet holonomy characterization and minimal n = 3 1-stick threshold in DER-25, endogenous forcing of non-trivial sheet-flip holonomy over trivial holonomy and the unforced choice of carrier size 10 over minimal n = 3 remain open in OWE-08.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `M2_indexed_context_family`, `M3_step_history_dynamics`, `ten_stick_carrier_and_period_four_necessity_admission`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `ProfilePreorderAndGenerator`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `ProfilePreorderAndGenerator` (`lean4/ProfilePreorderAndGenerator.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `scripts/profile_preorder_and_generator_models.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `ProfilePreorderAndGenerator` (`9` checked declaration(s)) and the executable checks in `scripts/profile_preorder_and_generator_models.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProfilePreorderAndGenerator`
- **Source File**: `lean4/ProfilePreorderAndGenerator.lean`
- **Verification Receipt**: `docs/profile_preorder_and_generator_verification.json`

### 2.2 Primary Declarations & Theorems
- `reflectIndex10_involutive`
- `reflect10_involutive`
- `stickLeft_reflect_eq_stickRight`
- `stickLeft_stickRight_raw_vs_reflResidual`
- `stickLeft_stickMid_reflResidual_pos`
- `proj2_intertwines_counterpart`
- `step4_two_projects_to_id_but_flips_sheet`
- `step4_period_four`
- `trivial_two_step_lift_also_intertwines`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `ProfilePreorderAndGenerator` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `scripts/profile_preorder_and_generator_models.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i64`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `ProfilePreorderAndGenerator` for which the target invariant fails in `scripts/profile_preorder_and_generator_models.py`, or by a receipt hash mismatch in `docs/profile_preorder_and_generator_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_genesis_and_sn_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-04`, `OWE-08`, `DER-04`, `DER-21`, `DER-25`
- **Downstream Children**: `DER-49`
