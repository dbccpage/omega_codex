---
id: "DER-129"
code: "L57-CANCELLATION-CERTIFICATE-DOMINATION"
title: "Cancellation Certificate on Integer Lists Exists Exactly When Per-Magnitude Domination Holds"
stage: "08_succession"
spine_rung: 3
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
dag_layer: "6_WDP_CANONICAL_REPLAY_AND_BRIDGE"
lean_module: "WitnessedDifference.CancellationCertificate"
lean_file: "fm/lean/Math/WitnessedDifference/CancellationCertificate.lean"
receipt: "dag/derivations/08_succession/evidence/lean_receipts/wdp_cancellation_certificate_verification.json"
parents:
  - "DER-71"
  - "DER-76"
  - "OWE-01"
children: []
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_cancellation_certificate_mutations.rs"
  - "code/rust/checks/checks_g07/src/bin/check_certificate_refusal.rs"
  - "code/rust/checks/checks_g07/tests/test_check_certificate_refusal.rs"
ledger_rows:
  - "N26"
  - "N29"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-129: Cancellation Certificate on Integer Lists Exists Exactly When Per-Magnitude Domination Holds

## §1. Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), FIXTURE (a decided finite instance), COMPUTED (a finite enumeration recorded in the node, bounded as stated), OWED (no Lean statement is carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: structural obstruction.

Carrier: lists of integers. `cnt v l` counts occurrences of `v`. `Rearr l m` means equal counts
at every integer (the chosen formalisation of "rearrangement"). `pairBlock [x1, .., xk]` is
`x1, -x1, .., xk, -xk`.

A certificate for `l` is a rearrangement of `l` into a block of exact-opposite pairs followed by
a residual that is all non-negative or all non-positive:

    Certificate l := exists pairs res, Rearr l (pairBlock pairs ++ res)
                                       and (NonnegAll res or NonposAll res).

Domination: `DominatedPos l := forall v > 0, cnt (-v) l <= cnt v l`, `DominatedNeg` the mirror,
`Dominated l := DominatedPos l or DominatedNeg l`.

Statement, in plain English: a list can be cancelled down to a single-signed remainder exactly
when, at every magnitude, one fixed sign has at least as many entries as the other:

    certificate_iff_dominated : Certificate l <-> Dominated l.

A zero total is neither necessary nor sufficient: `[2, -1, -1]` has total 0 and no certificate.

## §2. Derivation

Counting helpers. `cnt_append`, `cnt_pairBlock_balanced` (`cnt v = cnt (-v)` on a pair block),
`cnt_zero_of_nonneg`, `cnt_zero_of_nonpos`, `cnt_del`, `length_del`, `findNeg_some`,
`findNeg_none` (if no negative entry is found, the list is non-negative).

Certificate implies domination (`certificate_dominated`). Counts split over
`pairBlock pairs ++ res` by `cnt_append`; the pair block contributes equally to `v` and `-v`; a
non-negative residual contributes nothing at negative values, so `cnt (-v) l <= cnt v l` for
`v > 0`. The non-positive case is the mirror.

Domination implies certificate, positive side (`dominated_certificate_pos`). Descent on a fuel
bound `descent_pos`: if `findNeg l = none` the list is its own residual. Otherwise pick a negative
`x` with `cnt x l >= 1`; domination gives `cnt (-x) l >= 1`; delete one `x` and one `-x`.
`step_dominated` keeps `DominatedPos`; `step_rearr` puts the pair `(-x, x)` back at the front of
the block; `length_del` lowers the length so the fuel suffices.

Negative side (`dominated_certificate_neg`). Negate the list (`cnt_map_neg`, `nonneg_map_neg`),
apply the positive case, negate back.

`certificate_iff_dominated` joins the three. `rearr_of_perm`: a `List.Perm` gives `Rearr` (one
direction).

Fixtures (FIXTURE). `wedge = [-2,-2,-1,2,2,2]`: `wedge_total` (total 1), `wedge_no_certificate`.
`refusal = [2,-1,-1]`: `refusal_total` (total 0), `refusal_no_certificate`. `[1,2,-1]`:
`control_certificate`, `control_has_certificate`.

Negative fixtures. `signless_certificate_trivial` and `single_sign_needed`: without the sign
condition every list (the wedge included) has a rearrangement into an empty pair block plus
itself, so the single-sign clause carries the content. `pos_not_neg`, `neg_not_pos`: `[1]` and
`[-1]` are dominated in one orientation only.

## §3. Lean Correspondence

Module `WitnessedDifference.CancellationCertificate` in `fm/lean/Math/WitnessedDifference/CancellationCertificate.lean`, receipt `dag/derivations/08_succession/evidence/lean_receipts/wdp_cancellation_certificate_verification.json`: 28 theorems, axiom tally Quot.sound, propext: 25; none: 3. The receipt lists only `propext` and `Quot.sound` as allowed axioms; its recorded source hash matches the file on disk. This paper read the receipt and the source; it did not rebuild the module.

All 28 theorems of the receipt are bound to this node. Every name below was checked against a `theorem` declaration in the source file:

`cnt_append`, `cnt_pairBlock_balanced`, `cnt_zero_of_nonneg`, `cnt_zero_of_nonpos`, `cnt_del`, `length_del`, `findNeg_some`, `findNeg_none`, `certificate_dominated`, `step_dominated`, `step_rearr`, `descent_pos`, `cnt_map_neg`, `nonneg_map_neg`, `dominated_certificate_pos`, `dominated_certificate_neg`, `certificate_iff_dominated`, `rearr_of_perm`, `wedge_total`, `refusal_total`, `wedge_no_certificate`, `refusal_no_certificate`, `control_certificate`, `control_has_certificate`, `signless_certificate_trivial`, `single_sign_needed`, `pos_not_neg`, `neg_not_pos`.

Python checks named by the node (not run by this paper): `scripts/check_primitive_difference.py`, `tests/test_cancellation_certificate_mutations.py`, `scripts/check_certificate_refusal.py`, `tests/test_check_certificate_refusal.py`.

Rust counterpart: none is named by the node and none was found under `code/rust/src` for this id.

## §4. Admissions and Neighbours

Admissions named by the DAG node: `S0_lean_core_host`.

Edges:

- from `DER-71` (extends_to): DER-71 is zero-sum cycle conservation under coboundary edits on cochains; this module states a count criterion for pairing integers into opposites, a different statement, no import.
- from `DER-76` (extends_to): DER-76 is bare counting with disjoint additivity forcing an l1 cost on a window; this module is a per-magnitude count criterion for cancellation certificates, no import.
- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic.

## §5. Source Provenance and Differences

Recorded in the node: core-only reconstruction of 19L57G1@217130a
`research/natural_sections/lean/NaturalSections/SignRepair.lean`.

Differences recorded in the node: own `cnt` and `del`; negation for the second orientation; the
witness and separability parts of the source are not carried.

## §6. Limits and What Is Not Claimed

- Admissions without a catalog key, named in the node: the `List Int` carrier; the equal-count
  formalisation of rearrangement, chosen because core `Perm` and `erase` lemmas depend on
  `Classical.choice`; `DecidableEq Int`; the certificate shape.
- No minimum is claimed (not the fewest pairs, not the smallest residual).
- The converse of `rearr_of_perm` (equal counts give a permutation) is not carried.
- Integer weights only. Real-valued weights are open.
- The bounded and row censuses named by the node are Python checks
  (`scripts/check_certificate_refusal.py`), not Lean statements, and were not run here.
- This is a different statement from DER-71 (zero-sum cycle conservation on cochains) and DER-76
  (counting forces an l1 cost); neither is imported.

## §7. Discrepancies

None found between the DAG statement and the Lean source for the statements read.
