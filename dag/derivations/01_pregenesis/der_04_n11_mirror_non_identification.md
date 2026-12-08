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

- **Statement** The one-referent and two-referent assignments to the same two Bool presentations have the same accessible relation table and different referent-identity answers. No deterministic decoder of that table answers both correctly. Given decidable equality on the extra observation type, the enhanced report permits a correct decoder exactly when the added observation distinguishes those two assignments.
- **Holds On (Terms)** The two models share the presentation type Bool and the same swap-invariant observation. The target asks whether their two projections name the same referent. A decoder receives the table alone. The constructive completion further uses decidable equality on the value type of the extra observation. The registered DAG terms are `S0_lean_core_host` and `S2_symmetric_closure`.
- **Discharges / Extends** An equal table forces equal outputs. Contradictory target answers therefore obstruct decoding. An enhanced report pairs the table with the extra value. Testing whether this pair equals the one-referent model's enhanced report defines a correct decoder when the values differ. A constant extra value leaves the collision. Supplying the target bit suffices and leaves the question of how to obtain it open.
- **Counterexamples / Excluded Scope** The Unit projection identifies the two Bool presentations. Their presentation-level difference survives in the original table. The theorem concerns the stipulated two assignments and observation interface. An observation that a participant can actually obtain still needs its own receipt. As noted in `experiments/0_u0_u1_genesis_results/GENESIS.md`, the `rust_oracle` target (`code/rust/src/wdp/genesis_and_sn.rs`) differs from the live `code/rust/wdp/genesis_and_sn.rs` layout and this node carries a qualification on how external extra-observation terms are supplied (`U0` alone does not manufacture the target bit).
- **Lean / Rust / Receipt Pointers** `lean4/MirrorNonIdentification.lean` (historical source) · [Lean receipt](lean_receipts/mirror_non_identification_verification.json) · [Rust finite checks](../../../code/rust/tests/spine/distinction.rs) · [Rust WDP module](../../../code/rust/wdp/genesis_and_sn.rs) · [Evidence note](der_04/evidence/mirror_non_identification.md)

## Two checks on representation

Both models expose the same answer to the four ordered presentation pairs.

| Referent assignment | Projection of `false` and `true` | Accessible table | Same referent? |
| --- | --- | --- | --- |
| One referent | Both map to the sole value of Unit | `(false, true, true, false)` | `true` |
| Two referents | Each maps to itself in Bool | `(false, true, true, false)` | `false` |

countermodel: The constant map to Unit and the identity map on Bool give the same ordered observation and opposite referent-identity answers.

obstructs: A deterministic function of the observation alone cannot recover the referent-identity answer on both assignments.

countermodel: Under the constant map to Unit, the diagonal presentation pair `(false, false)` and the off-diagonal pair `(false, true)` both have referent pair `((), ())`. Their presentation-difference answers are `false` and `true`.

obstructs: Presentation inequality cannot be reconstructed as a Boolean function of the two projected referents in the one-referent model.

## Proof and finite replay

Lean's `identity_answer_correct` ties the Boolean target to equality of the two projections. The theorem `mirror_non_identification` excludes a single correct decoder, and `presentation_difference_does_not_descend` excludes recovery of presentation difference from the Unit pair. Both have empty axiom lists. The sufficiency direction of `extra_observation_completion` uses decidable equality. The retained receipt lists `propext` for that theorem, and checks all 19 module theorems against Lean 4.33.0. The Rust checks enumerate the finite decoder and extra-observation examples. `lean4/MirrorNonIdentification.lean#L63-L169` (historical source) · [Receipt](lean_receipts/mirror_non_identification_verification.json) · [Rust checks](../../../code/rust/tests/spine/distinction.rs#L128)

## Eschaton examples

The refusal and finite-chain profiles apply the same collision test to other questions. Silently presenting token 0 twice produces the same state as presenting it once. Counting refusals distinguishes the selected histories. Positions 2 and 3 in the chain on positions 0 through 5 share a radius-one report. More generally, at `2*d+3 ≤ n` no function of the radius-`d` report recovers every represented index. These are applications with their own specified carriers and evidence. Historical Eschaton pointers: `education/004_u1_genesis/primitives/omega_codex_eschaton/Report_Collision.md`, `lean4/OmegaCodexEschaton/ReportCollision.lean`, `lean4/OmegaCodexEschaton/ReportCollisionCompat.lean`, `verification/report_collision.json`, `verification/report_collision_compat.json`.
