---
id: "DER-04"
code: "N11-MIRROR-NON-IDENTIFICATION"
title: "n11_mirror_non_identification"
stage: "01_pregenesis"
status: "DERIVED"
uuid: "0a7daf53-03dd-519d-b9c4-7788904bd47c"
parents:
  - "OWE-01"
  - "OWE-03"
  - "DER-01"
children:
  - "OWE-06"
  - "DER-22"
  - "DER-25"
ledger_rows:
  - "N09"
  - "N10"
  - "N11"
  - "N12"
  - "N33"
lean_module: "MirrorNonIdentification"
lean_theorems:
  - "one_referent_assignment"
  - "two_referent_assignment"
  - "identity_answer_correct"
  - "same_accessible_relation"
  - "accessible_swap_invariant"
  - "identical_observations"
  - "different_identity_answers"
  - "observation_only_outputs_agree"
  - "mirror_non_identification"
  - "presentation_difference_does_not_descend"
  - "decoding_requires_fiber_constancy"
  - "fiber_constant_iff_separates"
  - "decoder_correct_of_separates"
  - "decodes_iff_fiber_constant"
  - "enhancement_separates_iff"
  - "extra_observation_completion"
  - "constant_extra_fails"
  - "target_bit_extra_suffices"
  - "target_answer_has_no_preferred_presentation"
rust_oracle: "code/rust/src/wdp/genesis_and_sn.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/modules.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-04: Mirror Non-Identification and Internal-vs-External Asymmetry

- **Statement** The two mirror assignments agree on their full accessible observation and differ on the referent-identity answer. A decoder from that observation alone cannot give the correct answer on both assignments. S2.3 applies the same collision test to refused duplicate inputs and finite chain profiles.
- **Holds On (Terms)** DER-04 holds on `S0_lean_core_host` and `S2_symmetric_closure`. The collision argument needs equality of the two reports and inequality of the required answers. The constructive two-case decoder uses decidable equality on the report type.
- **Discharges / Extends** The comparison specializes maintained MirrorNonIdentification and ReadoutDescent proofs to the frozen Refusal, RefusalFrontier, Generator and SeparationCapacity examples. Counting refusals distinguishes the selected two histories. At `2*d+3 ≤ n` no function of the radius-`d` report recovers every represented index of the chain.
- **Counterexamples / Excluded Scope** Two histories of lengths one and two can reach the same silent state. Positions 2 and 3 merge in the radius-one profile on positions 0 through 5. The stated cutoff concerns two strictly deep positions. The Paper 0 authorization dossier retains its supplied factorization and open bridge.
- **Lean / Rust / Receipt Pointers** [Native Lean](../../../lean4/OmegaCodexEschaton/ReportCollision.lean) · [Frozen comparison](../../../lean4/OmegaCodexEschaton/ReportCollisionCompat.lean) · [Native audit](../../../education/004_u1_genesis/primitives/omega_codex_eschaton/verification/report_collision.json) · [Comparison audit](../../../education/004_u1_genesis/primitives/omega_codex_eschaton/verification/report_collision_compat.json) · [Lesson](../../../education/004_u1_genesis/primitives/omega_codex_eschaton/Report_Collision.md).

countermodel: Silently presenting token 0 twice produces precisely the same data, tags and refusal count as presenting it once. The required history lengths are 2 and 1.

obstructs: The length of every input history cannot be reconstructed by a deterministic function of this silent state.

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-04` (`N11-MIRROR-NON-IDENTIFICATION`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
Under swap-equivariant access on S2Bool, internal observation-only procedures give identical outputs on both slots, whereas external referent-indexed identity queries distinguish them; symmetry-preserving multi-element offers avoid single-choice collapse on Fin 3.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S2_symmetric_closure`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `MirrorNonIdentification`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `MirrorNonIdentification` (`lean4/MirrorNonIdentification.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/genesis_and_sn.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `MirrorNonIdentification` (`19` checked declaration(s)) and the executable checks in `code/python/src/wdp/genesis_and_sn.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `MirrorNonIdentification`
- **Source File**: `lean4/MirrorNonIdentification.lean`
- **Verification Receipt**: `dag/derivations/01_pregenesis/lean_receipts/mirror_non_identification_verification.json`

### 2.2 Primary Declarations & Theorems
- `one_referent_assignment`
- `two_referent_assignment`
- `identity_answer_correct`
- `same_accessible_relation`
- `accessible_swap_invariant`
- `identical_observations`
- `different_identity_answers`
- `observation_only_outputs_agree`
- `mirror_non_identification`
- `presentation_difference_does_not_descend`
- `decoding_requires_fiber_constancy`
- `fiber_constant_iff_separates`
- `decoder_correct_of_separates`
- `decodes_iff_fiber_constant`
- `enhancement_separates_iff`
- `extra_observation_completion`
- `constant_extra_fails`
- `target_bit_extra_suffices`
- `target_answer_has_no_preferred_presentation`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `MirrorNonIdentification` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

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
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `MirrorNonIdentification` for which the target invariant fails in `code/python/src/wdp/genesis_and_sn.py`, or by a receipt hash mismatch in `dag/derivations/01_pregenesis/lean_receipts/mirror_non_identification_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_genesis_and_sn_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `DER-01`
- **Downstream Children**: `OWE-06`, `DER-22`, `DER-25`
