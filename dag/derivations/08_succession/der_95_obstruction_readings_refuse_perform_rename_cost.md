---
id: "DER-95"
code: "H3V-OBSTRUCTION-READINGS-M1-M2-REFUSE-PERFORM-RENAME-COST"
title: "Obstruction Readings on a Named One-Relation Change System: Local Cause vs Outcome, Refuse vs Perform, Injective Renaming, and Two Cost Measures"
stage: "08_succession"
spine_rung: 3
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
dag_layer: "3_POST_SEAL_SEPARATION_AND_RETENTION"
lean_module: "WitnessedDifference.ObstructionReadings"
lean_file: "fm/lean/WitnessedDifference/ObstructionReadings.lean"
receipt: "dag/derivations/08_succession/evidence/lean_receipts/wdp_obstruction_readings_verification.json"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-87"
  - "TFQ-0537"
  - "DER-09"
  - "DER-70"
  - "DER-18"
children:
  - "IMG-09"
  - "DER-96"
  - "DER-165"
  - "OWE-41"
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_obstruction_readings_mutations.rs"
ledger_rows:
  - "N04"
  - "N12"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-95: Obstruction Readings on a Named One-Relation Change System: Local Cause vs Outcome, Refuse vs Perform, Injective Renaming, and Two Cost Measures

## §1. Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), FIXTURE (a decided finite instance), COMPUTED (a finite enumeration recorded in the node, bounded as stated), OWED (no Lean statement is carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: operational specification of a change system. Nothing is performed or witnessed.

Carrier: a state `St` lists terms `T : List Nat`, asserted pairs `A : List (Nat x Nat)` (read
`x r y`) and two names `a`, `b`. `Step17 s s'` (a `Type`) has four kinds of change: add a term,
add an assertion between present terms, remove an asserted pair, identify two distinct present
terms. Adding `x r x` is not banned; it is called obstructed.

Two readings of "obstructed":

- M1, local cause (`Step17.ObstructedM1`): the change adds `x r x`, or identifies `u`, `v` with
  `u r v` or `v r u` asserted.
- M2, outcome (`Step17.ObstructedM2`): the resulting state asserts some `x r x` (`HasXrx`).

`Reach17 s t n` is `n` changes none of which is M1-obstructed (the refuse reading);
`ReachAll s t n` is `n` changes of any kind (the perform reading).

What is stated, in plain English:

1. M1 implies M2 always, and they agree on loop-free states. They differ on a state that already
   has a loop.
2. Refusing keeps loops out for ever: from `givenA` (terms 0, 1; `0 r 1`) no unobstructed sequence
   reaches a state with a loop. Performing reaches one in one change.
3. A cost inequality `costA t <= n + 3` (and `costB t <= n + 4`) holds along unobstructed
   sequences from the given state and fails once obstructed changes are performed.
4. Injective renaming of terms commutes with everything above.
5. Two cost measures (number of changes, signed size difference) order the two listed results
   `cleared` and `oneTerm` oppositely, and the fewest-changes value depends on the listing order.

## §2. Derivation

Own list tools. `dedup` keeps one copy of each pair: `mem_dedup`, `dedup_nodup`, `dedup_of_nodup`,
`dedup_idem`, `length_dedup_le`, `dedup_map`, `dedup_filter`, `nodup_filter`.

Readings. `hasXrx_iff_any` gives a Boolean test, so `hasXrx_iff_not_loopFree` and
`loopFree_iff_not_hasXrx` hold with no excluded middle. `mem_identify` describes the assertions of
an identified state as the image under `merge u v`. `adding_xrx_obstructed` and
`hasXrx_identify_iff` (on a loop-free state, identification creates a loop iff `u r v` or `v r u`
is asserted; this is DER-87's `identification_obstructed_iff`) give `m1_imp_m2` and
`m1_iff_m2_of_loopFree`. `loopy_disagree` is the fixture where M2 holds and M1 does not.

Invariants. `Step17.loopFree_out` and `Reach17.loopFree`: unobstructed changes keep loop-freeness.
Every change, obstructed or not, keeps well-formedness, non-empty terms, merged names and
repeat-free listings: `Step17.wf`, `Step17.nonempty`, `Step17.names_stay_merged`, `Step17.nodup`
(with `merge_mem_filter`), and `ReachAll.wf`, `ReachAll.nonempty`, `ReachAll.names_stay_merged`,
`ReachAll.nodup`. `Reach17.toReachAll`, `ReachAll.zero_eq`, `ReachAll.one_step` are structural.

Refuse versus perform. `given_fixture` shows the hypotheses are inhabited. `no_xrx_unobstructed`:
`Reach17 givenA t n` implies `not (HasXrx t)`. `refusal_does_not_enter`: adding `0 r 0` is
M1-obstructed, is one `ReachAll` change, and its result is reached by no `Reach17` sequence.
`identify_given_eq`, `reach_cleared`, `reach_oneTerm` name the listed results.
`perform_first_givenA`: the identification of 0 and 1 is obstructed, reaches `oneLoop` in one
change, `oneLoop` is unreachable unobstructed, and `oneTerm` is reached in two changes both ways.
`remove_first_eq_perform_first` (with `merge_eq_left_iff`): on a loop-free `s`,

    ((s.remove (u,v)).remove (v,u)).identify u v = (s.identify u v).remove (u,u),

and `remove_first_needs_loopFree` is the countermodel without loop-freeness.

Cost bound. `miss s x y` is 0 if `x r y` is asserted and 1 otherwise; `costA s = size s + 2 * lostA s`
where `lostA` counts destroyed givens (`costB` likewise for `givenB`). Helper facts: `miss_le_one`,
`miss_of_mem`, `miss_le_of_subset`, `miss_remove_of_ne`, `miss_identify`, `identify_keeps_apart`,
`size_remove`, `size_identify`. One unobstructed change raises the cost by at most one
(`Step17.costA_le`, `Step17.costB_le`), so `Reach17.costA_le : costA t <= costA s + n` and
`Reach17.costB_le`. At the given states this is

    cost_lower_bound_A : Reach17 givenA t n -> costA t <= n + 3
    cost_lower_bound_B : Reach17 givenB t n -> costB t <= n + 4.

Task: reach `t` from the given state. Comparison class: `Reach17` sequences. Cost measure: the
number of changes `n`. It is a lower bound on `n` only. `cost_bound_attained` gives equality at
`cleared` (n = 1) and `oneTerm` (n = 2). `cost_bound_fails_A` and `cost_bound_fails_B`: over
`ReachAll` the same inequality fails at `oneLoop` after one change (`costA oneLoop = 6`,
`costB oneLoop = 8`). `Reach17.arb_gone` and its `ReachAll` countermodel `arb_not_gone` are the
same pattern for "merged names leave `a r b` unasserted".

Renaming. For injective `pi`: `renamePair_injective`, `mem_rename_T`, `mem_rename_A`,
`filter_ne_map`, `rename_remove`, `merge_rename`, `rename_identify`, `rename_commutes` (all four
changes), `obstructedM1_cast`, `Step17.renamed_obstructedM1`, `hasXrx_rename`, `loopFree_rename`,
`Reach17.rename`, `ReachAll.rename`. `rename_needs_injective` is the countermodel for a constant
map; `rename_succ_fixture` is a positive instance.

Two cost measures. `FewestChanges t k := Reach17 givenA t k and (forall n, ReachAll givenA t n -> k <= n)`:
the minimum over all sequences, attained by an unobstructed one. `fewest_unique`;
`fewest_cleared : FewestChanges cleared 1`; `fewest_oneTerm : FewestChanges oneTerm 2`, whose
lower bound is `merged_needs_two` (via `Step17.merged_names_has_xrx`). With
`addedCount s = size s - size givenA`, `additions_diverge` records the values -1 and -2, so the two
measures order `cleared` and `oneTerm` oppositely. `fewest_depends_on_listing`: `clearedRev` has
the same terms as `cleared` in the other order and is not one change from `givenA`.

## §3. Lean Correspondence

Module `WitnessedDifference.ObstructionReadings` in `fm/lean/WitnessedDifference/ObstructionReadings.lean`, receipt `dag/derivations/08_succession/evidence/lean_receipts/wdp_obstruction_readings_verification.json`: 83 theorems, axiom tally Quot.sound, propext: 73; none: 6; propext: 4. The receipt lists only `propext` and `Quot.sound` as allowed axioms; its recorded source hash matches the file on disk. This paper read the receipt and the source; it did not rebuild the module.

All 83 theorems of the receipt are bound to this node. Every name below was checked against a `theorem` declaration in the source file:

`mem_dedup`, `dedup_nodup`, `dedup_of_nodup`, `dedup_idem`, `length_dedup_le`, `dedup_map`, `dedup_filter`, `nodup_filter`, `hasXrx_iff_any`, `hasXrx_iff_not_loopFree`, `loopFree_iff_not_hasXrx`, `mem_identify`, `adding_xrx_obstructed`, `hasXrx_identify_iff`, `m1_imp_m2`, `m1_iff_m2_of_loopFree`, `loopy_disagree`, `Step17.loopFree_out`, `merge_mem_filter`, `Step17.wf`, `Step17.nonempty`, `Step17.names_stay_merged`, `Step17.nodup`, `Reach17.toReachAll`, `Reach17.loopFree`, `ReachAll.wf`, `ReachAll.nonempty`, `ReachAll.names_stay_merged`, `ReachAll.nodup`, `ReachAll.zero_eq`, `ReachAll.one_step`, `given_fixture`, `no_xrx_unobstructed`, `identify_given_eq`, `reach_cleared`, `reach_oneTerm`, `refusal_does_not_enter`, `perform_first_givenA`, `merge_eq_left_iff`, `remove_first_eq_perform_first`, `remove_first_needs_loopFree`, `miss_le_one`, `miss_of_mem`, `miss_le_of_subset`, `miss_remove_of_ne`, `miss_identify`, `identify_keeps_apart`, `size_remove`, `size_identify`, `Step17.costA_le`, `Step17.costB_le`, `Reach17.costA_le`, `Reach17.costB_le`, `cost_lower_bound_A`, `cost_lower_bound_B`, `cost_bound_fails_A`, `cost_bound_fails_B`, `cost_bound_attained`, `Reach17.arb_gone`, `arb_not_gone`, `renamePair_injective`, `mem_rename_T`, `mem_rename_A`, `filter_ne_map`, `rename_remove`, `merge_rename`, `rename_identify`, `rename_commutes`, `obstructedM1_cast`, `Step17.renamed_obstructedM1`, `hasXrx_rename`, `loopFree_rename`, `Reach17.rename`, `ReachAll.rename`, `rename_needs_injective`, `rename_succ_fixture`, `Step17.merged_names_has_xrx`, `merged_needs_two`, `fewest_unique`, `fewest_cleared`, `fewest_oneTerm`, `fewest_depends_on_listing`, `additions_diverge`.

Python checks named by the node (not run by this paper): `scripts/check_primitive_difference.py`, `tests/test_obstruction_readings_mutations.py`.

Rust counterpart: none is named by the node and none was found under `code/rust/src` for this id.

## §4. Admissions and Neighbours

Admissions named by the DAG node: `S0_lean_core_host`, `S5_additive_cost_target`, `M3_step_history_dynamics`.

Edges:

- from `OWE-01` (requires_admission): ObstructionReadings requires the Lean core host S0_lean_core_host.
- from `OWE-03` (requires_admission): ObstructionReadings requires the additive cost target S5_additive_cost_target: the cost of a sequence is its number of changes, and costA, costB and addedCount are additive in listed terms and pairs.
- from `OWE-04` (requires_admission): ObstructionReadings requires step history dynamics M3_step_history_dynamics: Reach17 and ReachAll index states by sequences of changes.
- from `DER-87` (derives): ObstructionReadings imports IdentificationObstruction: LoopFree is its Legal read on the asserted pairs, St.identify uses its merge, and the identification case of m1_iff_m2_of_loopFree is its identification_obstructed_iff (merge_eq_merge, merge_self_left, merge_self_right are used as stated there).
- from `TFQ-0537` (extends_to): PointedRelation is not imported. Its point of contact is that an asserted pair of a loop-free state has two different ends, used inline; loopy_disagree gives a state with a loop on which the two obstruction readings part.
- from `DER-09` (extends_to): DER-09 separates refusal modes that leave a data state unchanged from modes that change it. ObstructionReadings compares refusing with performing an obstructed change on a different, specified change system (no_xrx_unobstructed against perform_first_givenA). RetentionAndRefusal is not imported.
- from `DER-70` (extends_to): AdmissionCount bounds a potential per step and sums it along a run. ObstructionReadings uses the same shape on a named one-relation state (Step17.costA_le, Reach17.costA_le) and shows that the resulting bound holds for unobstructed sequences and fails once obstructed changes are performed (cost_bound_fails_A). AdmissionCount is not imported.
- from `DER-18` (extends_to): Boundary case for the strict no-return law of DER-18: the change system here has removals and identifications that lower St.size (size_remove, size_identify), so St.size is not a strictly increasing measure, and the second cost measure addedCount is negative on both listed results. Nothing is imported from the module of DER-18.
- to `IMG-09` (extends_to): ObstructionReadings specifies obstructed and unobstructed changes of a finite state and compares refusing with performing. The finite constructor tasks of IMG-09, with admissible and obstructed transformations, would read such a specification. No physical or thermodynamic reading is made in the module.
- to `DER-96` (derives): ObstructionProtocolWitnesses imports ObstructionReadings: its St, changes, LoopFree, HasXrx, givenA, oneLoop, Step17, Reach17 and ReachAll carry the refusal-memory part, with hasXrx_identify_iff, loopFree_iff_not_hasXrx, no_xrx_unobstructed, perform_first_givenA, given_fixture, adding_xrx_obstructed and ReachAll.nodup in the arguments.
- to `DER-165` (derives): The finite computation instantiates 9 statements of this module at a stated bound and extends none of them beyond it.
- to `OWE-41` (motivates_bridge): ObstructionReadings carries the lower bound and attainment at two listed targets and leaves attainment at every loop-free well-formed target open.

## §5. Source Provenance and Differences

Recorded in the node: core-only reconstruction on lists of H3V7N5QF@e38945d
`lean4/Seventeenth/State.lean`, `Step.lean`, `Perform.lean`, `Answers.lean`, `Rename.lean` and
`lean4/Twentieth/Order.lean`, with definitions from `lean4/H3V7N5QF/Finite.lean` and `Cost.lean`.

Differences recorded in the node: lists with an own `dedup` replace finite sets; no excluded
middle; the cost bound is derived on `Reach17` directly because Omega has no base step relation on
this carrier; lower bounds for the fewest-changes values are added; the failure of the bound is
stated as failure of a named inequality on a named class.

## §6. Limits and What Is Not Claimed

- Admissions outside the catalog, named in the node: carrier `List Nat` with states as listings,
  names `a = 0` and `b = 1`, reading M1 for `Reach17`, the cost formulas `costA`, `costB`, the
  reading `addedCount`, `Function.Injective` for renamings, `LoopFree` where stated.
- The cost statements are lower bounds on a change count plus attainment at two listed targets.
  Attainment for every loop-free well-formed target is not carried; it is OWE-41.
  The OWE-41 paper (its §8) notes that `fewest_depends_on_listing` already gives a target,
  `clearedRev`, at which attainment as worded in OWE-41 fails on this list carrier. That
  refutation is checked in Lean by the module `fm/lean/WitnessedDifference/Owe41Counterexample.lean`
  (theorem `owe41_counterexample : ¬ ∃ n, Reach17 givenA clearedRev n ∧ n + 3 = costA clearedRev`,
  which imports this module and uses `fewest_depends_on_listing` and `Reach17.toReachAll`); it
  is not a by-hand computation. It refutes the `givenA` half of the original OWE-41 formulation
  only. A candidate replacement (a listing hypothesis, or a conclusion up to permutation of
  listings) is OPEN and is not discharged; OWE-41 stays OWED.
- Fewest-changes values are properties of listings (`fewest_depends_on_listing`), not of states
  up to reordering.
- Not carried: the base-step embedding of the source, and the two computed checks the node names
  (order-invariance-20, named-round-equals-cost-18).
- The out-edge to IMG-09 is a reading only. No physical or thermodynamic claim is made.

## §7. Discrepancies

None found between the DAG statement and the Lean source for the statements read.
