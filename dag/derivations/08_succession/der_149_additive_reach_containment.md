---
id: "DER-149"
code: "H3V-ADDITIVE-REACH-CONTAINMENT"
title: "Additions-Only Reachability Is Containment, With Unique Length and No Return"
stage: "08_succession"
spine_rung: 3
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
dag_layer: "5_INTERNAL_METATHEORY"
lean_module: "WitnessedDifference.AdditiveReachContainment"
lean_file: "fm/lean/Math/WitnessedDifference/AdditiveReachContainment.lean"
receipt: "dag/derivations/08_succession/evidence/lean_receipts/wdp_additive_reach_containment_verification.json"
parents:
  - "DER-18"
  - "OWE-01"
  - "OWE-04"
  - "OWE-03"
children: []
rust_checks:
  - "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g08/tests/test_additive_reach_containment_mutations.rs"
ledger_rows:
  - "N12"
  - "N18"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-149: Additions-Only Reachability Is Containment, With Unique Length and No Return

## §1. Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), FIXTURE (a decided finite instance), COMPUTED (a finite enumeration recorded in the node, bounded as stated), OWED (no Lean statement is carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: formal distinction.

Two carriers, both inside an explicit bound `N`:

- Third seed, `St`: a term predicate `T : Nat -> Bool`, an assertion predicate
  `A : Nat -> Nat -> Bool`, two names. `size N s` = number of terms below `N` plus number of
  asserted pairs in the `N x N` grid.
- Counted seed, `MSt`: the same with a multiplicity `M : Nat -> Nat -> Nat` in place of `A`.
  `size4 N s` = terms plus total multiplicity mass.

A step (`Step N`, `Step4 N`) is one addition: a term, or one assertion (one unit of multiplicity).
`Reach N s t n` is `n` additions.

In plain English: if you may only add, you can get from `s` to `g` exactly when `g` contains `s`,
every route has the same length, that length is the size difference, and you never come back.

    step_size          : Step N s t -> size N t = size N s + 1
    reach_iff_contains : Legal g -> Wf N g -> ((exists n, Reach N s g n) <-> Contains s g)
    exact_length       : Contains s g -> Legal g -> Wf N g ->
                         exists n, Reach N s g n and n + size N s = size N g
                                   and forall m, Reach N s g m -> m = n

Here `Legal g` is no loop, and `Wf N g` is: all terms below `N`, and assertions only between
present terms. The counted seed has the same three statements with pointwise `M p <= M' p`.

Minimum. Task: reach `t` from `s`. Comparison class: additions-only step sequences. Cost measure:
number of steps. Value: the size difference, attained and unique.

## §2. Derivation

Generic chains. For any step relation with a measure that rises by exactly one per step:
`Chain.trans`, `Chain.eq_of_zero`, `chain_measure` (`mu t = mu s + n`), `chain_length_unique`,
`chain_antisymm` (reaching both ways forces `n = 0`, `m = 0`, `s = t`), `chain_plus_succ`,
`chain_plus`, and `chain_no_return`, which is `InternalMetatheory.strict_measure_no_return`
(DER-18) applied to the chain.

Bounded sums. `anyLt_eq_true`, `anyLt_false`, `cnt_congr`, `cnt_mono`, `cnt_bump`, `cnt2_congr`,
`cnt2_mono`, `cnt2_bump` (raising one cell of a bounded sum raises the sum by one), `ind_le`,
`and_not_true`, `bool_eq_of`, `St.ext`, `MSt.ext`.

Third seed. `step_size` from `cnt_bump` / `cnt2_bump`; then `reach_size`, `reach_length_unique`,
`reach_antisymm`, `reach_no_return` are the chain facts. Containment: `contains_refl`,
`contains_trans`, `step_contains`, `reach_contains`, `contains_size_le`. Invariants:
`step_legal`, `step_closed`, `reach_legal`, `reach_closed`.

Containment implies reachability. `progress`: if `Contains s g`, `Legal g`, `Wf N g`, then
`s = g` or some step `s -> s'` has `Contains s' g` (add a missing term first; if no term is
missing, add a missing assertion). `reach_of_contains_aux` iterates `progress` with the size gap
as fuel; `reach_of_contains`. Then `reach_iff_contains`, `reach_iff_contains_size :
Reach N s g n <-> Contains s g and size N g = size N s + n`, and `exact_length`.

Counted seed. The same chain with `step4_size`, `reach4_size`, `reach4_length_unique`,
`reach4_antisymm`, `reach4_no_return`, `contains4_refl`, `contains4_trans`, `step4_contains`,
`reach4_contains`, `reach4_mult_le` (multiplicities never fall), `step4_legal`, `step4_closed`,
`reach4_legal`, `reach4_closed`, `contains4_size_le`, `progress4`, `reach4_of_contains_aux`,
`reach4_of_contains`, `reach4_iff_contains`, `reach4_iff_contains_size`, `exact_length4`.

Comparison. `Simple s` means `M <= 1`; `supp` forgets multiplicity. `contains4_iff_contains`,
`size_supp`, `supp_legal`, `supp_wf`, and `reach4_iff_reach : Reach4 N s t n <->
Reach N (supp s) (supp t) n` for simple `s`, `t` with `t` legal and well formed.

Instances. `s0_g0_contains`, `g0_legal`, `g0_wf`, `third_example` (2 steps, not 3);
`m0_m1_contains`, `m1_legal`, `m1_wf`, `counted_example` (2 steps, not 1).

Negative fixtures. `loop_unreachable`, `loop_unreachable4` (contained, well formed, not legal,
unreachable); `dangling_unreachable`, `dangling_unreachable4` (contained, legal, not closed,
unreachable); `not_simple_length_differs` (a doubled multiplicity takes two counted steps while
the supports take one); `source_simple_needed`; `reach_bound` and `big_term_unreachable` (a term
above the bound); `restricted_size_jump` (the legacy size, which counts multiplicity only between
present terms, rises by two in one step on a state with off-term mass).

## §3. Lean Correspondence

Module `WitnessedDifference.AdditiveReachContainment` in `fm/lean/Math/WitnessedDifference/AdditiveReachContainment.lean`, receipt `dag/derivations/08_succession/evidence/lean_receipts/wdp_additive_reach_containment_verification.json`: 84 theorems, axiom tally Quot.sound, propext: 57; none: 25; propext: 2. The receipt lists only `propext` and `Quot.sound` as allowed axioms; its recorded source hash matches the file on disk. This paper read the receipt and the source; it did not rebuild the module.

All 84 theorems of the receipt are bound to this node. Every name below was checked against a `theorem` declaration in the source file:

`Chain.trans`, `Chain.eq_of_zero`, `chain_measure`, `chain_length_unique`, `chain_antisymm`, `chain_plus_succ`, `chain_plus`, `chain_no_return`, `anyLt_eq_true`, `anyLt_false`, `cnt_congr`, `cnt_mono`, `cnt_bump`, `cnt2_congr`, `cnt2_mono`, `cnt2_bump`, `ind_le`, `and_not_true`, `bool_eq_of`, `St.ext`, `step_size`, `reach_size`, `reach_length_unique`, `reach_antisymm`, `reach_no_return`, `contains_refl`, `contains_trans`, `step_contains`, `reach_contains`, `step_legal`, `step_closed`, `reach_legal`, `reach_closed`, `contains_size_le`, `progress`, `reach_of_contains_aux`, `reach_of_contains`, `reach_iff_contains`, `reach_iff_contains_size`, `exact_length`, `MSt.ext`, `step4_size`, `reach4_size`, `reach4_length_unique`, `reach4_antisymm`, `reach4_no_return`, `contains4_refl`, `contains4_trans`, `step4_contains`, `reach4_contains`, `reach4_mult_le`, `step4_legal`, `step4_closed`, `reach4_legal`, `reach4_closed`, `contains4_size_le`, `progress4`, `reach4_of_contains_aux`, `reach4_of_contains`, `reach4_iff_contains`, `reach4_iff_contains_size`, `exact_length4`, `contains4_iff_contains`, `size_supp`, `supp_legal`, `supp_wf`, `reach4_iff_reach`, `s0_g0_contains`, `g0_legal`, `g0_wf`, `third_example`, `m0_m1_contains`, `m1_legal`, `m1_wf`, `counted_example`, `not_simple_length_differs`, `loop_unreachable`, `dangling_unreachable`, `loop_unreachable4`, `dangling_unreachable4`, `source_simple_needed`, `reach_bound`, `big_term_unreachable`, `restricted_size_jump`.

Python checks named by the node (not run by this paper): `scripts/check_primitive_difference.py`, `tests/test_additive_reach_containment_mutations.py`.

Rust counterpart: `code/rust/math/information_theory/succession/additive_reach_containment.rs` is present in the working tree and
names DER-149 in its header (finite instances of the theorems above). It was written in the same
wave as this paper and was not run or checked here.

## §4. Admissions and Neighbours

Admissions named by the DAG node: `S0_lean_core_host`, `M1_carrier_multiplicity`, `M3_step_history_dynamics`, `S5_additive_cost_target`.

Edges:

- from `DER-18` (derives): Imports InternalMetatheory and uses strict_measure_no_return for the no-return statements.
- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic.
- from `OWE-04` (requires_admission): The counted seed puts multiplicities on assertions; worked example only, OWE-04 is not discharged. Reachability is stated over step sequences with step counts.
- from `OWE-03` (requires_admission): The cost is the number of steps and equals a size difference.

## §5. Source Provenance and Differences

Recorded in the node: core-only reconstruction of H3V7N5QF@e38945d `lean4/Third/Cost.lean`,
`Fourth/Cost.lean`, `Fourth/Contain.lean`, `Fourth/Compare.lean`.

Differences recorded in the node: the Finset carrier is replaced by bounded functions; the legacy
WF name clause is dropped (unused); the source's WF hypothesis of `reach4_iff` is dropped because
the size here sums over the whole bounded grid, and `restricted_size_jump` shows why the legacy
form needs it.

## §6. Limits and What Is Not Claimed

- Admissions without a catalog key, named in the node: carrier of `Bool`- and `Nat`-valued
  functions with an explicit bound `N`; size as bounded sums; `DecidableEq` on `Nat`.
- The step rule is additions only and is supplied. With removal or identification none of this
  holds (compare DER-95, where size can fall).
- The counted seed uses multiplicities (`M1_carrier_multiplicity`) as a worked example. The node
  states that this module does not discharge OWE-04.
- Not carried: the legacy clause "up to writing iff some embedding" (`Rename.lean`); no renaming
  notion is built here.
- The statements are degenerate at `N = 0` and `N = 1` (node).
- The length is a `Nat` of the host. "The number of additions is the size difference" is derived;
  the naturals themselves are not recovered from it.

## §7. Discrepancies

None found between the DAG statement and the Lean source for the statements read.
