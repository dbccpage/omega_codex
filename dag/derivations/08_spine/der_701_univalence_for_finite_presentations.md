---
id: "DER-701"
code: "SPINE-R6-UNIVALENCE-PRICE-AND-TRUNCATION"
title: "Univalence for Presentations Relative to the Host: Isomorphic Presentations Are Identified in the Quotient; with Lean's Equality the Untruncated Form Holds Exactly at Presentations with No Automorphism but the Identity"
stage: "08_spine"
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.PresentationIdentity"
lean_file: "fm/lean/Math/WitnessedDifference/PresentationIdentity.lean"
receipt: "dag/derivations/08_spine/evidence/lean_receipts/wdp_presentation_identity_verification.json"
parents:
  - "OWE-01"
  - "DER-700"
children:
  - "OWE-350"
rust_checks:
  - "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g08/bin/check_presentation_identity.rs"
  - "code/rust/checks/checks_g08/tests/test_check_presentation_identity.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-701: Univalence for Presentations Relative to the Host

Spine rung 6, exit test: "A univalence statement for finite presentations, or a recorded
obstruction to one." This node gives the truncated statement in Lean, and says exactly where
Lean's identity type stops. The untruncated form is owed to a univalent host (OWE-350).

## §1. Mathematical Statement

**Claim label: DERIVED.** Layer: formal distinction.

1. `PresIso.ofEq : P = Q -> PresIso P Q` (same carrier and readout types) sends `rfl` to
   `refl` (`PresIso.ofEq_rfl`). It is one-to-one, because an equality in Lean has at most
   one proof (`ofEq_injective`).
2. Untruncated univalence at `P`, read as "every automorphism of `P` is `ofEq h` for some
   `h : P = P`", holds exactly when every automorphism of `P` equals `refl`
   (`univalent_at_iff_rigid`).
3. A limit of the host. `xorObs` (carrier `Bool`, readout `xor`, zero meaning `false`) has
   the automorphism `negIso` (negate the carrier, keep the readout), and `negIso` is not
   `refl` (`negIso_ne_refl`). So not every automorphism of `xorObs` comes from a Lean
   equality (`xorObs_aut_not_from_host_eq`). This says that a Lean equality has at most one
   proof; it says nothing against univalence for the Codex. The untruncated form is planned
   for a Cubical Agda track (`../08_finite_to_continuum/cubical_agda_track.md`, OWE-350).
4. Truncated univalence. Bundle a presentation with its types (`Pres`, in `Type 1`). The
   relation "some `PresIso` exists" is an equivalence (`iso_refl`, `iso_symm`, `iso_trans`);
   in the quotient `PresClass`, two presentations are equal exactly when isomorphic
   (`identify_iff_iso`). A reading that agrees on isomorphic presentations factors through
   the quotient (`reading_factors`) and the factor is unique (`reading_factor_unique`).
5. What the truncation forgets: the quotient keeps whether an isomorphism exists and not
   which one; at `xorObs` there are two different ones (`truncation_forgets_choice`).

Reading (no theorem): equivalent presentations may be identified, as classes. Keeping the
isomorphism as well needs identity types with more than one proof, which Lean does not have.

## §2. Lean Correspondence

Module `WitnessedDifference.PresentationIdentity`, receipt
`dag/derivations/08_spine/evidence/lean_receipts/wdp_presentation_identity_verification.json`. This node's 12 theorems:
`PresIso.ofEq_rfl`, `ofEq_injective`, `univalent_at_iff_rigid`, `negIso_ne_refl`,
`xorObs_aut_not_from_host_eq`, `iso_refl`, `iso_symm`, `iso_trans`, `reading_factors`,
`truncation_forgets_choice` (no axioms); `reading_factor_unique` (`Quot.sound`);
`identify_iff_iso` (`propext`, `Quot.sound`). No `Classical.choice`, no `sorry`, no Mathlib.

## §3. Executable checks (finite presentations)

`code/rust/math/information_theory/identity.rs` and the independent census `check_presentation_identity`
in `code/rust/checks/checks_g08` (separate code; it does not use the kernel module) enumerate every lawful presentation with carrier `0..n-1` and readouts
`0..m-1` for (n, m) in (1,1), (1,2), (1,3), (2,1), (2,2), (2,3), (3,1), (3,2). Both report the
same counts:

| n, m | presentations | rigid (every automorphism from a Lean equality) | classes | largest automorphism group |
| --- | --- | --- | --- | --- |
| 1, 1 | 1 | 1 | 1 | 1 |
| 1, 2 | 4 | 4 | 2 | 1 |
| 1, 3 | 12 | 6 | 3 | 2 |
| 2, 1 | 1 | 0 | 1 | 2 |
| 2, 2 | 20 | 8 | 8 | 2 |
| 2, 3 | 156 | 72 | 21 | 4 |
| 3, 1 | 1 | 0 | 1 | 6 |
| 3, 2 | 522 | 420 | 55 | 6 |

At these bounds both checks find that a canonical form (least image over all carrier and
readout permutations) is constant on each class and isomorphic to its presentation, so
"isomorphic" is decided by comparing canonical forms. Task: decide whether two presentations
are isomorphic. Comparison class: all pairs of permutations of carrier and readouts. Cost
measure: images computed, at most n! * m! per presentation. No lower bound is claimed.

## §4. Admissions and limits

Admissions: Lean 4.33 core (S0); `propext` and `Quot.sound` for the quotient. Carriers are
`Type`, bundled presentations are in `Type 1`. Equality in the quotient iff isomorphism is not univalence in a univalent host. Owed: the
untruncated form in a univalent host (OWE-350, open); open: whether the Codex yields it on its own. The decision procedure is stated only
in the executable checks, not in Lean.
