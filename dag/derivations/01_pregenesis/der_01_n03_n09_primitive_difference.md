---
id: "DER-01"
code: "N03-N09-PRIMITIVE-DIFFERENCE"
title: "n03_n09_primitive_difference"
stage: "01_pregenesis"
status: "DERIVED"
uuid: "97440996-4c68-53fc-bf68-fb6fd0864fcf"
parents:
  - "OWE-01"
  - "OWE-02"
children:
  - "DER-02"
  - "DER-04"
  - "DER-36"
  - "DER-45"
  - "DER-83"
  - "DER-86"
ledger_rows:
  - "N03"
  - "N04"
  - "N05"
  - "N06"
  - "N08"
lean_module: "PrimitiveDifference"
lean_theorems:
  - "irrefl_witness_ne"
  - "irrefl_iff_soundness"
  - "universal_soundness_iff_entails_irrefl"
  - "local_pair_does_not_force_irrefl"
  - "S2_legacy_reading"
  - "S2_irrefl"
  - "counterpart_involution"
  - "counterpart_ne"
  - "counterpart_characterization"
  - "counterpart_unique"
  - "swap_preserves_relation"
  - "counterpart_equivariant"
  - "no_swap_fixed_participant"
  - "no_invariant_unary_separator"
  - "difference_correct"
  - "binary_difference_swap_invariant"
  - "binary_difference_nonconstant"
  - "nontrivial_output_action"
  - "identified_witness_violates_irrefl"
  - "reject_iff_identifies"
  - "reject_invariant_under_input_swap"
  - "reject_invariant_under_output_swap"
  - "registered_refusal_correct"
  - "registered_refusal_on_collapse"
  - "registered_acceptance_on_identity"
  - "static_relation_does_not_force_refusal"
rust_oracle: "code/rust/src/wdp/genesis_and_sn.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/modules.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-01: Primitive Difference, Soundness Equivalence, and Two-Slot Counterpart Involution

- **Statement** For a relation on a supplied type, irreflexivity is equivalent to every related pair having unequal ends. The symmetric off-diagonal Boolean relation has a unique counterpart for each point. In S2.1, the one-way and reciprocal Boolean relations have the same collision verdict after any supplied labeling map.
- **Holds On (Terms)** DER-01 holds on `S0_lean_core_host` and `S1_off_diagonal_pair_witness`. The local inequality needs a relation, a related pair, and global irreflexivity. The positive partition theorem also takes symmetry and cotransitivity.
- **Discharges / Extends** S2.1 compares the maintained primitive and three-point results with the selected frozen PrimDiff, PrimitiveCore and Apartness statements. The relation and the evidence for the designated pair are supplied.
- **Counterexamples / Excluded Scope** A self-loop fits on one point. An empty relation fits on two different labels. A reciprocal edge between two of three points leaves the third isolated. A term of the relation carries no record of physical registration.
- **Lean / Rust / Receipt Pointers** [Native Lean](../../../lean4/OmegaCodexEschaton/PrimitiveWitness.lean) · [Frozen comparison](../../../lean4/OmegaCodexEschaton/PrimitiveWitnessCompat.lean) · [Native audit](../../../education/004_u1_genesis/primitives/omega_codex_eschaton/verification/primitive_witness.json) · [Comparison audit](../../../education/004_u1_genesis/primitives/omega_codex_eschaton/verification/primitive_witness_compat.json) · [Three-card lesson](../../../education/004_u1_genesis/primitives/omega_codex_eschaton/Primitive_Witness.md).

countermodel: With precisely the two arrows A → B and B → A, the complement relates A to C and C to B while failing to relate A to B.

obstructs: Irreflexivity and symmetry alone cannot identify a given difference relation with the complement of an equivalence.


## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-01` (`N03-N09-PRIMITIVE-DIFFERENCE`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
Global pairwise soundness of a relation R (every related pair is non-identical) is equivalent to irreflexivity of R; a local off-diagonal pair does not force global irreflexivity on larger carriers; on Bool, S2 is irreflexive, symmetric, and complete off-diagonal with unique counterpart involution.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S1_off_diagonal_pair_witness`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `PrimitiveDifference`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `PrimitiveDifference` (`lean4/PrimitiveDifference.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/genesis_and_sn.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `PrimitiveDifference` (`26` checked declaration(s)) and the executable checks in `code/python/src/wdp/genesis_and_sn.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `PrimitiveDifference`
- **Source File**: `lean4/PrimitiveDifference.lean`
- **Verification Receipt**: `dag/derivations/01_pregenesis/lean_receipts/primitive_difference_verification.json`

### 2.2 Primary Declarations & Theorems
- `irrefl_witness_ne`
- `irrefl_iff_soundness`
- `universal_soundness_iff_entails_irrefl`
- `local_pair_does_not_force_irrefl`
- `S2_legacy_reading`
- `S2_irrefl`
- `counterpart_involution`
- `counterpart_ne`
- `counterpart_characterization`
- `counterpart_unique`
- `swap_preserves_relation`
- `counterpart_equivariant`
- `no_swap_fixed_participant`
- `no_invariant_unary_separator`
- `difference_correct`
- `binary_difference_swap_invariant`
- `binary_difference_nonconstant`
- `nontrivial_output_action`
- `identified_witness_violates_irrefl`
- `reject_iff_identifies`
- `reject_invariant_under_input_swap`
- `reject_invariant_under_output_swap`
- `registered_refusal_correct`
- `registered_refusal_on_collapse`
- `registered_acceptance_on_identity`
- `static_relation_does_not_force_refusal`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `PrimitiveDifference` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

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
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `PrimitiveDifference` for which the target invariant fails in `code/python/src/wdp/genesis_and_sn.py`, or by a receipt hash mismatch in `dag/derivations/01_pregenesis/lean_receipts/primitive_difference_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_genesis_and_sn_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-02`
- **Downstream Children**: `DER-02`, `DER-04`, `DER-36`, `DER-45`, `DER-83`, `DER-86`
