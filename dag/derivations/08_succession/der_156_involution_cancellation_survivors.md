---
id: "DER-156"
code: "PFP-SIGN-REVERSING-INVOLUTION-CANCELLATION-SURVIVORS"
title: "Sign-Reversing Involution Cancellation of a Signed Sum, with Survivors and Countermodels"
stage: "08_succession"
spine_rung: 3
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
dag_layer: "4_LOCAL_GLOBAL_AND_L1_GEOMETRY"
lean_module: "WitnessedDifference.InvolutionCancellation"
lean_file: "fm/lean/Math/WitnessedDifference/InvolutionCancellation.lean"
receipt: "dag/derivations/08_succession/evidence/lean_receipts/wdp_involution_cancellation_verification.json"
parents:
  - "OWE-01"
  - "DER-91"
children: []
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_involution_cancellation_mutations.rs"
ledger_rows:
  - "N27"
  - "N28"
  - "OQ-02"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-156: Sign-Reversing Involution Cancellation of a Signed Sum, with Survivors and Countermodels

## §1. Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), FIXTURE (a decided finite instance), COMPUTED (a finite enumeration recorded in the node, bounded as stated), OWED (no Lean statement is carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: formal distinction. No physical reading and no search reading.

Setting: a type `X` with decidable equality, a sign `sigma : X -> Bool` read as `+1 / -1`
(`sgn`), integer weights `w : X -> Int`, and the contribution `contrib sigma w x = sgn (sigma x) * w x`.
`sumL f L` is the sum of `f` over a list.

In plain English: if the terms of a signed sum can be paired off by a map that flips the sign and
keeps the weight, the sum is zero; unpaired terms that are all non-negative are what is left.

    signed_sum_zero :
      L.Nodup ->
      (forall x in L, I x in L) ->            -- closed
      (forall x in L, I (I x) = x) ->         -- involutive
      (forall x in L, sigma (I x) = !sigma x) -> -- sign-reversing
      (forall x in L, w (I x) = w x) ->       -- weight-preserving
      sumL (contrib sigma w) L = 0

    signed_sum_survivors : the four laws on P (duplicate-free) and every survivor in S
      contributing >= 0 give  sumL contrib (P ++ S) = sumL contrib S  and  0 <= that sum.

A decided Boolean gate `pairingOk` that checks duplicate-freeness and the four laws implies the
zero sum with no further hypothesis. Each hypothesis has a countermodel.

## §2. Derivation

Sum tools. `sumL_append`, `sumL_congr`, `sumL_neg`, `sumL_zero`, `sumL_swap` (exchange of two
finite sums), `sumL_nonneg`, `sumL_pick` (on a duplicate-free list, the sum of the indicator of
one present element times `f` is `f` at that element), `sgn_not : sgn (!b) = - sgn b`.

No fixed point. `sign_reversing_not_fixed`: if `sigma (I x) = !sigma x` then `I x != x`. So
fixed-point-freeness is derived, not assumed.

Zero sum by double counting (`signed_sum_zero`). Write `c = contrib sigma w`. Sign reversal and
weight preservation give `c (I x) = - c x` on `L`. Closure, involutivity and duplicate-freeness
let `sumL_pick` and `sumL_swap` evaluate the double sum of `c y` over pairs with `y = I x` in two ways:
one double sum equals both `sum c` and `- sum c`, so the integer sum is 0.

Survivors (`signed_sum_survivors`). `sumL_append` splits `P ++ S`; the `P` part is 0; the `S`
part is non-negative by `sumL_nonneg`. Disjointness of `P` and `S` is not needed for the identity.

Gate. `pairing_gate_sound : pairingOk sigma w I L = true -> sumL (contrib sigma w) L = 0`.
`gate_needs_nodup_check`: the laws-only gate `pairingLawsOk` accepts `[0, 1, 0]` whose sum is 1,
so the duplicate check is part of the gate.

Fixtures (FIXTURE). `p = +1, n = -1, s = +2` with the swap of `p` and `n`: `pns_verified` (gate
accepts, paired part 0, survivor 2, total 2), `pns_survivors`, `pns_identity_refused` (the
identity pairing is refused). The contributions `+2, -1, -1`: `two_minus_one_minus_one_sum`
(total 0), `two_minus_one_minus_one_no_pairing` (none of the 27 self-maps of three elements is
involutive, sign-reversing and weight-preserving), `two_minus_one_minus_one_no_partial_certificate`
(no subset with the four laws on it and non-negative contributions off it, for any self-map). So
a zero sum does not imply a pairing.

Negative fixtures, each stating all the other hypotheses: `needs_closed`, `needs_weight`,
`needs_sign_reversal`, `needs_nodup`, `needs_involutive`, `survivors_need_nonneg`.

## §3. Lean Correspondence

Module `WitnessedDifference.InvolutionCancellation` in `fm/lean/Math/WitnessedDifference/InvolutionCancellation.lean`, receipt `dag/derivations/08_succession/evidence/lean_receipts/wdp_involution_cancellation_verification.json`: 25 theorems, axiom tally Quot.sound, propext: 17; none: 2; propext: 6. The receipt lists only `propext` and `Quot.sound` as allowed axioms; its recorded source hash matches the file on disk. This paper read the receipt and the source; it did not rebuild the module.

All 25 theorems of the receipt are bound to this node. Every name below was checked against a `theorem` declaration in the source file:

`sumL_append`, `sumL_congr`, `sumL_neg`, `sumL_zero`, `sumL_swap`, `sumL_nonneg`, `sumL_pick`, `sgn_not`, `sign_reversing_not_fixed`, `signed_sum_zero`, `signed_sum_survivors`, `pairing_gate_sound`, `pns_verified`, `pns_identity_refused`, `pns_survivors`, `needs_closed`, `needs_weight`, `needs_sign_reversal`, `needs_nodup`, `needs_involutive`, `survivors_need_nonneg`, `gate_needs_nodup_check`, `two_minus_one_minus_one_sum`, `two_minus_one_minus_one_no_pairing`, `two_minus_one_minus_one_no_partial_certificate`.

Python checks named by the node (not run by this paper): `scripts/check_primitive_difference.py`, `tests/test_involution_cancellation_mutations.py`.

Rust counterpart: none is named by the node and none was found under `code/rust/src` for this id.

## §4. Admissions and Neighbours

Admissions named by the DAG node: `S0_lean_core_host`.

Edges:

- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic.
- from `DER-91` (extends_to): DER-91 has single-pair cancellation inside a boundary computation (ite_pair_cancel, d2_zero_unrestricted); it has no involution-indexed sum. This module adds whole-sum cancellation by a sign-reversing involution, survivors and countermodels, without importing it.

## §5. Source Provenance and Differences

Recorded in the node: core-only reconstruction of PFP@8050c66
`papers/pfp/002_pfp_signed_presentations_and_search_frontier/paper.md` section 5,
`papers/pfp/001_pfp_discrete_cochain_retraction_and_toy_involutions/lean4/InvolutionLaws.lean`
(`pair_cancellation`), `code/certificate_gate.py` (`verify_sign_free`), and the 011 demo_2
`meron_witness.py` (`verify_meron_witness`) and `aggregate_recreations.py` debate fixture.
PFP is not one of the three legacy repositories listed in the worker brief; the revision is as
recorded in the node and was not re-read here.

Differences recorded in the node: fixed-point-freeness is derived from sign reversal; the whole
sum replaces the single pair; weights are `Int`, not `Nat`; survivor disjointness is not needed;
the gate is a decided Boolean check that also decides duplicate-freeness; the legacy
`negative_coverage` check is not a separate Boolean (it corresponds to the survivor hypothesis).

## §6. Limits and What Is Not Claimed

- Admissions named in the node: Lean core host; an arbitrary duplicate-free list carrier with
  `DecidableEq`; the sign set by construction; the pairing map supplied; `Int` scaling of rational
  data.
- The involution is supplied. Finding one is open (node), and `two_minus_one_minus_one_no_pairing`
  shows one need not exist even when the sum is zero.
- No minimum is claimed.
- Rational weights beyond integer scaling are not treated.
- This module is on rung 3 for its cancellation law (paired opposite contributions compose to
  nothing). It does not import DER-91 and makes no boundary-operator statement.

## §7. Discrepancies

None found between the DAG statement and the Lean source for the statements read.
