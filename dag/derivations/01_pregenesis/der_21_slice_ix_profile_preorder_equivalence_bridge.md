---
id: "DER-21"
code: "SLICE-IX-PROFILE-PREORDER-EQUIVALENCE-BRIDGE"
title: "slice_ix_profile_preorder_equivalence_bridge"
stage: "01_pregenesis"
status: "DERIVED"
uuid: "c86a20d7-0e39-5588-89b1-6b4be75076f0"
parents:
  - "OWE-01"
  - "OWE-04"
  - "DER-03"
  - "DER-09"
children:
  - "DER-22"
  - "DER-23"
  - "DER-25"
  - "DER-26"
  - "DER-34"
  - "DER-35"
  - "DER-43"
ledger_rows:
  - "N14"
  - "N15"
  - "N19"
lean_module: "ProfilePreorderAndGenerator"
lean_theorems:
  - "profileEquiv_refl"
  - "profileEquiv_symm"
  - "profileEquiv_trans"
  - "profileEquiv_equivalence"
  - "mutualComp_refl_of_preorder"
  - "mutualComp_symm"
  - "mutualComp_trans_of_preorder"
  - "mutualComp_equivalence_of_preorder"
  - "profileEquiv_iff_mutualComp_of_preorder"
  - "mutualComp_iff_rel_of_symmetric"
  - "profileEquiv_iff_rel_of_equivalence"
  - "boolLeq_preorder"
  - "directed_not_rel_ne_class_ineq_on_preorder"
  - "profileEquiv_strictly_generalizes_mutualComp_without_refl"
  - "collapseMap_mk"
  - "collapseMap_surjective"
  - "failed_identification_retains_two_classes"
  - "collapseMap_injective_iff_reverse_refinement"
  - "symmetry_failure_retains_multiplicity"
  - "coarse_zero_coexists_with_fine_nonzero"
rust_oracle: "code/rust/src/wdp/genesis_and_sn.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/modules.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-21: Profile-Equality vs. Mutual-Comparability Preorder and Quotient Retention Bridge (N19)

- **Statement** On any carrier `alpha` and binary relation `E`, complete incoming+outgoing profile equality (`ProfileEquiv E`) is always an equivalence relation (`profileEquiv_equivalence`), and mutual comparability (`MutualComp E`) coincides with `ProfileEquiv E` when `E` is a preorder (`profileEquiv_iff_mutualComp_of_preorder`), while `D2` on `Bool` shows `ProfileEquiv` strictly generalizes `MutualComp` without reflexivity (`profileEquiv_strictly_generalizes_mutualComp_without_refl`). For any `RelationRefinement fine coarse`, `collapseMap` is surjective (`collapseMap_surjective`) and injective iff reverse refinement holds (`collapseMap_injective_iff_reverse_refinement`), retaining fine classes and fine nonzero defects inside coarse zero classes.

- **Holds On (Terms)** Registered terms are `S0_lean_core_host`, `M2_indexed_context_family`, and `M3_step_history_dynamics` (`OWE-01`, `OWE-04`), extending `DER-03` and `DER-09`. Equivalence of `MutualComp E` assumes `IsPreorder E`.

- **Discharges / Extends** Bridges preorders, profile equivalence, and refinement collapse maps (`failed_identification_retains_two_classes`, `coarse_zero_coexists_with_fine_nonzero`). Feeds `DER-22`, `DER-23`, `DER-25`, `DER-26`.

- **Counterexamples / Excluded Scope** Without reflexivity (`D2` on `Bool`), `MutualComp` fails equivalence while `ProfileEquiv` still succeeds (`profileEquiv_strictly_generalizes_mutualComp_without_refl`). On a strict coarsening (`boolLeq` / `RelationRefinement`), `collapseMap` loses injectivity and hides fine nonzero kernel defects inside coarse zero classes.

- **Lean / Rust / Receipt Pointers** [ProfilePreorderAndGenerator Lean](../../../fm/lean/AnomalonCosmos/ProfilePreorderAndGenerator.lean) · [Lean receipt](evidence/lean_receipts/profile_preorder_and_generator_verification.json) · [Rust WDP module](../../../code/rust/wdp/genesis_and_sn.rs) · [Rust WDP tests](../../../code/rust/tests/port/wdp/modules.rs)

countermodel: Under `D2` on `Bool` (non-reflexive), `MutualComp` fails reflexivity; under strict relation coarsening (`coarse_zero_coexists_with_fine_nonzero`), two distinct fine classes map to the same coarse class under `collapseMap`.

obstructs: Dropping reflexivity invalidates `MutualComp` equivalence, and coarsening `ProfileEquiv` blocks class recovery without reverse refinement.

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-21` (`SLICE-IX-PROFILE-PREORDER-EQUIVALENCE-BRIDGE`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
On any carrier alpha and binary relation E : alpha -> alpha -> Prop, complete incoming+outgoing profile equality ProfileEquiv E is an equivalence relation, and mutual comparability MutualComp E is an equivalence relation whenever IsPreorder E holds. For any preorder E, ProfileEquiv E x y <-> MutualComp E x y (profileEquiv_iff_mutualComp_of_preorder), and for any equivalence relation E, ProfileEquiv E x y <-> E x y (profileEquiv_iff_rel_of_equivalence), while D2 on Bool shows that ProfileEquiv strictly generalizes MutualComp without reflexivity (profileEquiv_strictly_generalizes_mutualComp_without_refl) and boolLeq shows that directed non-relation does not coincide with class inequality (directed_not_rel_ne_class_ineq_on_preorder). For any RelationRefinement fine coarse, collapseMap is surjective (collapseMap_surjective) and injective iff reverse refinement holds (collapseMap_injective_iff_reverse_refinement), retaining distinct fine classes and fine nonzero Kernel defects inside coarse zero classes (failed_identification_retains_two_classes, symmetry_failure_retains_multiplicity, coarse_zero_coexists_with_fine_nonzero).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `M2_indexed_context_family`, `M3_step_history_dynamics`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `ProfilePreorderAndGenerator`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `ProfilePreorderAndGenerator` (`fm/lean/Studies/ProfilePreorderAndGenerator.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/genesis_and_sn.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `ProfilePreorderAndGenerator` (`20` checked declaration(s)) and the executable checks in `code/python/src/wdp/genesis_and_sn.py` within the declared finite discrete model.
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
- `profileEquiv_refl`
- `profileEquiv_symm`
- `profileEquiv_trans`
- `profileEquiv_equivalence`
- `mutualComp_refl_of_preorder`
- `mutualComp_symm`
- `mutualComp_trans_of_preorder`
- `mutualComp_equivalence_of_preorder`
- `profileEquiv_iff_mutualComp_of_preorder`
- `mutualComp_iff_rel_of_symmetric`
- `profileEquiv_iff_rel_of_equivalence`
- `boolLeq_preorder`
- `directed_not_rel_ne_class_ineq_on_preorder`
- `profileEquiv_strictly_generalizes_mutualComp_without_refl`
- `collapseMap_mk`
- `collapseMap_surjective`
- `failed_identification_retains_two_classes`
- `collapseMap_injective_iff_reverse_refinement`
- `symmetry_failure_retains_multiplicity`
- `coarse_zero_coexists_with_fine_nonzero`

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
- **Upstream Parents**: `OWE-01`, `OWE-04`, `DER-03`, `DER-09`
- **Downstream Children**: `DER-22`, `DER-23`, `DER-25`, `DER-26`, `DER-34`, `DER-35`, `DER-43`
