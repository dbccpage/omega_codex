---
id: "DER-700"
code: "SPINE-R6-PRESENTATION-ISO-RECORD-LAWS"
title: "Presentation Isomorphisms Are Fixed by Their Two Forward Maps; Associativity, Units and Inverses as Equalities of Records; the Pair Map Does Not Fix the Record"
stage: "08_spine"
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.PresentationIdentity"
lean_file: "fm/lean/Math/WitnessedDifference/PresentationIdentity.lean"
receipt: "dag/derivations/08_spine/evidence/lean_receipts/wdp_presentation_identity_verification.json"
parents:
  - "OWE-01"
  - "DER-130"
children:
  - "DER-701"
rust_checks:
  - "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g08/bin/check_presentation_identity.rs"
  - "code/rust/checks/checks_g08/tests/test_check_presentation_identity.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-700: Presentation Isomorphisms Are Fixed by Their Two Forward Maps; Record Laws

Spine rung 6, "Identity of presentations". This node meets the discharge criterion written in
OWE-30 (legacy 19L57G1@217130a, research/closed_family/CLAIM_LEDGER.md, row CF-18, first
part): core-only Lean theorems of the record equalities, and a carried pair of `PresIso`
records with equal pair maps that are not equal as records.

## §1. Mathematical Statement

**Claim label: DERIVED.** Layer: formal distinction. Objects from DER-130
(`WitnessedDifference.FamilyClosureNaturality`): an observer `DiffObs X R` (carrier `X`,
readout `delta : X -> X -> R`, a zero predicate whose induced relation is an equivalence), a
bijection `Bij A B` given with an explicit two-sided inverse, and a presentation isomorphism
`PresIso P Q` (a carrier bijection and a readout bijection carrying `delta` and the zero
predicate).

1. A bijection is fixed by its forward map: if `e.fwd = f.fwd` then `e.bwd = f.bwd` and
   `e = f` (`Bij.bwd_eq_of_fwd_eq`, `Bij.ext`).
2. A presentation isomorphism is fixed by its carrier forward map and its readout forward
   map (`PresIso.ext`).
3. As equalities of records, for all `K : PresIso P Q`, `L : PresIso Q W`, `M : PresIso W V`:
   `(K.trans L).trans M = K.trans (L.trans M)`; `(refl P).trans K = K`;
   `K.trans (refl Q) = K`; `K.trans K.symm = refl P`; `K.symm.trans K = refl Q`;
   `K.symm.symm = K`.
4. The pair map does not fix the record. `offImageObs` has one carrier point, readouts
   `Bool x Bool`, `delta` constantly `(false, false)`, zero meaning first component `false`.
   `offImageSwap` keeps the carrier and swaps the readouts `(true, false)` and
   `(true, true)`, which lie off the image of `delta`. Its pair map equals that of `refl`
   (`offImage_pair_maps_equal`), and it is a different record (`offImage_records_differ`).

So the laws on `mapPair` carried by DER-130 are strictly weaker than the record laws: the
readout bijection is free off the image of `delta`, and `mapPair` does not see it.

## §2. Lean Correspondence

Module `WitnessedDifference.PresentationIdentity`, receipt
`dag/derivations/08_spine/evidence/lean_receipts/wdp_presentation_identity_verification.json`. This node's 12 theorems:
`Bij.bwd_eq_of_fwd_eq`, `Bij.ext`, `PresIso.ext`, `PresIso.trans_assoc`,
`PresIso.refl_trans`, `PresIso.trans_refl`, `PresIso.trans_symm`, `PresIso.symm_trans`,
`PresIso.symm_symm` (each depends on `Quot.sound` only, through `funext`);
`swapHigh_swapHigh`, `offImage_pair_maps_equal`, `offImage_records_differ` (no axioms).
No `Classical.choice`, no `sorry`, no Mathlib. Imports `WitnessedDifference.FamilyClosureNaturality` only.

## §3. Executable checks

`code/rust/math/information_theory/identity.rs` (test `readout_free_off_the_image`) and
the independent census `check_presentation_identity` in `code/rust/checks/checks_g08`
(the off-image fixture) find the second
automorphism of the one-point presentation with four readout codes. The census in both checks
that automorphisms are closed under composition and inverse at the stated bounds. The kernel's
public `is_iso` and `image` refuse a carrier or readout map that is not a permutation (wrong
length, repeated or out-of-range entries) and a malformed presentation, so no such map can be
accepted as a `PresIso`.

## §4. Admissions and limits

Admissions: Lean 4.33 core (S0); `funext`, which in core rests on `Quot.sound`. Carriers are
`Type`. OWE-30 is not edited by this node; whether its bucket changes is left to review.
