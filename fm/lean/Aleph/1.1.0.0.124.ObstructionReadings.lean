import WitnessedDifference.IdentificationObstruction

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/ObstructionReadings.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Obstruction readings: local cause, outcome, refuse, perform

Source: H3V7N5QF at revision `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`, files
* `lean4/Seventeenth/State.lean` (`LoopFree`, `HasXrx`, `hasXrx_iff_not_legal`,
  `hasXrx_iff_not_loopFree`, `loopyWitness`, `loopyWitness_hasXrx`);
* `lean4/Seventeenth/Step.lean` (`Step17`, `Step17.obstructedM1`, `Step17.obstructedM2`,
  `Step17.unobstructed`, `adding_xrx_obstructed`, `m1_iff_m2_of_loopFree`,
  `Step17.loopFree_out`, `Step17.no_xrx_of_unobstructed`, `Step17.wf`, `Step17.nonempty`,
  `Step17.names_stay_merged`, `loopy_m1_allows`, `loopy_m2_obstructs`, `Reach17`,
  `ReachAll`, `Reach17.loopFree` and the `Reach17.*` / `ReachAll.*` invariants);
* `lean4/Seventeenth/Embed.lean` (carried: `fewest_changes17_lower_A`,
  `fewest_changes17_lower_B`; read and not carried, see "Not carried" below:
  `Step.toStep17`, `Step.unobstructed17`, `Step17.toStep`, `Reach.toReach17`,
  `Reach17.toReach`, `fewest_changes17_A`, `fewest_changes17_B`);
* `lean4/Seventeenth/Perform.lean` (`oneLoop`, `identify_givenA_eq`, `identify_givenB_eq`,
  `mergedA_hasXrx`, `names_merged_with_loop`, `cost_not_lower_bound_A`,
  `cost_not_lower_bound_B`, `arb_not_gone`, `add_ara_reach`, `add_ara_hasXrx`,
  `add_ara_not_unobstructed`);
* `lean4/Seventeenth/Answers.lean` (`remove_first_eq_perform_first`, `perform_first_givenA`,
  `perform_first_intermediate_has_xrx`, `perform_first_not_a_base_step`,
  `refusal_does_not_enter`);
* `lean4/Seventeenth/Rename.lean` (`rename`, `rename_addTerm`, `rename_addAssertion`,
  `rename_remove`, `merge_rename`, `rename_identify`, `Step17.rename`, `Reach17.rename`,
  `ReachAll.rename`, `loopFree_rename`);
* `lean4/Twentieth/Order.lean` (`addedCount`, `cleared`, `reach_cleared`, `added_cleared`,
  `added_oneTerm`, `additions_diverge`);
* the base files those build on, for the definitions and statements used below only:
  `lean4/H3V7N5QF/Finite.lean` (`St`, `St.Legal`, `St.WF`, `St.addTerm`, `St.addAssertion`,
  `St.remove`, `St.identify`, `St.size`, `identify_keeps_apart`),
  `lean4/H3V7N5QF/Cost.lean` (`miss`, `lostA`, `lostB`, `costA`, `costB`, `Step.costA_le`,
  `Step.costB_le`, `Reach.arb_gone_for_good`, `givenA`, `givenB`, `fewest_changes_lower_A`,
  `fewest_changes_lower_B`), `lean4/H3V7N5QF/Paths.lean` (`oneTerm`, `givenA_to_oneTerm`),
  `lean4/H3V7N5QF/Answers.lean` (`remove_obstruction_first_or_last`).
The source is built on an external finite-set library and closes `hasXrx_iff_not_legal`,
`m1_iff_m2_of_loopFree` and `Step17.loopFree_out` with excluded middle. This module is a
Lean 4.33 core-only reconstruction on lists.

What follows the source closely, so that some short lines coincide with it: the shape of
`St`, `St.WF`, `HasXrx`, the four constructors of `Step17`, `Reach17`, `ReachAll`,
`ObstructedM1`, `ObstructedM2`, the cost formulas, the statements that keep a source name,
and the case structure of the invariant and cost-step arguments (a case split on the kind
of change, an induction on the sequence). What is new: every list lemma (`dedup`, filters,
renaming of lists), the arguments without excluded middle, the cost bound on `Reach17`,
the failure statements on `ReachAll`, the fewest-changes lower bounds and the negative
fixtures. Count by an independent review, taken before `dedup_of_nodup`, `dedup_idem` and
`fewest_depends_on_listing` were added: 154 of 793 code lines (19.4 percent; comments and
blank lines left out) equal a line of the cited source files; 118 of these have at most 25
characters (case headers, short closing steps) and about 36 are longer (`St.WF`, `HasXrx`,
the statement of `remove_first_eq_perform_first`, statements of the renaming lemmas).

Layer: operational specification. The module specifies a change system (four kinds of
change on a finite state), two readings of "this change is obstructed", and two ways of
counting. Its unreachability and lower-bound statements are facts about that specified
system over the comparison classes named below. It is not a performed witnessing: no run
of any process is recorded here.

Imports. `WitnessedDifference.IdentificationObstruction` (DER-87) is imported and used:
`merge` is its identification map, `LoopFree` is its `Legal` read on the asserted pairs, and
the identification case of `m1_iff_m2_of_loopFree` is its `identification_obstructed_iff`
(through `mem_identify` and `hasXrx_identify_iff`); `merge_eq_merge`, `merge_self_left` and
`merge_self_right` are used as stated there. `WitnessedDifference.PairExcessCost` (DER-88)
is not imported: its carrier (terms numbered `0 … n − 1`, two relations, counted atoms, no
names) is a different one, and none of its statements applies to the named one-relation
state used here. `WitnessedDifference.PointedRelation` is not imported: the only point of
contact is "an asserted pair of a loop-free state has two different ends", which is used
inline.

## Contents

* `St`: listed terms `T`, listed asserted pairs `A`, and the terms named `a` and `b`. The
  four changes `St.addTerm`, `St.addAssertion`, `St.remove`, `St.identify`.
* `Step17 s s'` (a `Type`): the four kinds of change with their presence side-conditions and
  no ban on `x r x`. `Step17.ObstructedM1` (local cause: the added pair is `x r x`, or the
  identified terms are asserted one way or the other), `Step17.ObstructedM2` (outcome: the
  resulting state asserts some `x r x`), `Step17.Unobstructed` (not M1).
* `m1_imp_m2` (every state), `m1_iff_m2_of_loopFree` (loop-free states), `loopy_disagree`
  (a state with a loop where a change is M2-obstructed and not M1-obstructed).
* `hasXrx_iff_not_loopFree`, `Step17.loopFree_out`, `Reach17.loopFree`.
* Invariants of every change, obstructed or not: `Step17.wf`, `Step17.nonempty`,
  `Step17.names_stay_merged`, `Step17.nodup`, and the same along `ReachAll`
  (`Reach17.toReachAll` carries them to `Reach17`).
* Refuse and perform on `givenA`: `no_xrx_unobstructed`, `refusal_does_not_enter`,
  `perform_first_givenA`, `remove_first_eq_perform_first`.
* Cost: `Step17.costA_le`, `Step17.costB_le`, `cost_lower_bound_A`, `cost_lower_bound_B`
  (unobstructed sequences), `cost_bound_fails_A`, `cost_bound_fails_B` (all sequences),
  `cost_bound_attained`.
* Names: `Reach17.arb_gone`, `arb_not_gone`.
* Renaming by an injective map: `rename_commutes`, `rename_remove`, `rename_identify`,
  `Step17.renamed`, `Step17.renamed_obstructedM1`, `hasXrx_rename`, `loopFree_rename`,
  `Reach17.rename`, `ReachAll.rename`.
* Two cost measures: `FewestChanges`, `merged_needs_two`, `fewest_cleared`,
  `fewest_oneTerm`, `addedCount`, `additions_diverge`.

## Bounds and minima: task, comparison class, cost measure

1. `cost_lower_bound_A`, `cost_lower_bound_B`. Task: reach a state `t` from `givenA`
   (from `givenB`). Comparison class: finite sequences of changes none of which is
   M1-obstructed (`Reach17`). Cost measure: the number of changes `n`. Bound:
   `costA t ≤ n + 3` (`costB t ≤ n + 4`), where `3 = costA givenA` and `4 = costB givenB`.
   This is a lower bound only; that it is attained for every loop-free well-formed target
   (the source's `fewest_changes17_A`, `fewest_changes17_B`) is not carried. It is attained
   at the two targets of item 2 (`cost_bound_attained`).
   The same inequality over the larger class of all sequences (`ReachAll`, obstructed
   changes performed) is false: `cost_bound_fails_A`, `cost_bound_fails_B`.
2. `fewest_cleared`, `fewest_oneTerm`, `merged_needs_two`. Task: reach the listed state
   `cleared` (the listed state `oneTerm`; for `merged_needs_two`, any state whose two names
   are on one term and which asserts no `x r x`) from `givenA`. Comparison class: all finite
   `Step17` sequences from `givenA`, obstructed changes included (`ReachAll`); the minimum
   is attained inside the smaller class `Reach17`, so it is the minimum over both classes.
   Cost measure: the number of changes. Values: `1` and `2`. The values `1` and `2` in
   `fewest_cleared` and `fewest_oneTerm` belong to these two listings: the reordered listing
   `clearedRev` of the same terms is not one change from `givenA`
   (`fewest_depends_on_listing`). `merged_needs_two` does not depend on the listing.
3. Second cost measure, `addedCount`: the signed difference of `St.size` between the
   reached state and `givenA`. It is a function of the endpoint, not of the sequence. On
   the same task and class it gives `−1` for `cleared` and `−2` for `oneTerm`, so the two
   measures order the two results oppositely (`additions_diverge`).

## Admissions, by name

* `S0_lean_core_host`: Lean 4.33 core as host logic.
* `M3_step_history_dynamics`: `Reach17` and `ReachAll` index states by a sequence of
  changes.
* `S5_additive_cost_target`: the cost of a sequence is its number of changes; `costA`,
  `costB` and `addedCount` are additive in listed terms and listed pairs.
* `chosen carrier List Nat`: terms and asserted pairs are lists. A state is a listing; two
  listings of the same sets are different states. `St.identify` keeps one copy of each
  resulting pair (`dedup`, with `mem_dedup`, `dedup_nodup`, `dedup_of_nodup`, `dedup_idem`),
  and `Step17.nodup` states that every change keeps listings free of repeats, so `St.size`
  counts terms and asserted pairs on every state reached from a repeat-free one.
  `FewestChanges cleared 1` and `FewestChanges oneTerm 2` are about these two listings, and
  the number does depend on the listing: `fewest_depends_on_listing` gives `clearedRev`,
  with the terms of `cleared` listed in the other order, which is not one change from
  `givenA`. `merged_needs_two` and `no_xrx_unobstructed` do not depend on the listing.
* `chosen names a = 0, b = 1`: `givenA`, `givenB` and the witnesses are written with these.
* `chosen reading M1` (local cause) for `Unobstructed` and `Reach17`; M2 (outcome) is the
  other reading, and the two are compared, not identified.
* `chosen cost formula`: `costA`, `costB` (size plus two for each destroyed given) are the
  source's formulas, taken as definitions.
* `chosen reading addedCount`: "what is added" is read as the signed size difference to
  `givenA`. It is negative when more is removed than added and it does not count addition
  steps; no other reading of "additions" is examined.
* `Function.Injective π` for every renaming statement, and `LoopFree s` wherever stated.

## Differences from the source

* Restated on lists: the source's states are finite sets from an external library.
* Constructive restatement: the source closes `hasXrx_iff_not_legal` by contradiction and
  `Step17.loopFree_out` by double-negation elimination. Here the asserted pairs are a list,
  the search for `x r x` is decidable, and the same two statements are carried with no
  excluded middle. `m1_iff_m2_of_loopFree` likewise.
* Added: `m1_imp_m2` holds on every state, so only the direction M2 → M1 needs
  loop-freeness.
* Added: `Step17.costA_le` and `Step17.costB_le` hold for every unobstructed change of
  every state; the source's version assumes the state legal. `cost_lower_bound_A` and
  `cost_lower_bound_B` are derived here on `Reach17` directly, not transferred from a base
  step relation, because Omega has no base step relation or base cost bound on this carrier.
* Restated: the source's `cost_not_lower_bound_A` says `¬ costA t ≤ 1 + 3` at one state.
  `cost_bound_fails_A` states which bound fails and on which class: the inequality
  `costA t ≤ n + 3`, which holds on `Reach17`, is not true of every `ReachAll givenA t n`.
* Restated: the source's `arb_not_gone` is paired with the statement it speaks about.
  `Reach17.arb_gone` holds on unobstructed sequences; `arb_not_gone` gives the performed
  identification and a `ReachAll` countermodel to the same statement.
* Added: the lower bounds in `fewest_cleared`, `fewest_oneTerm`, `merged_needs_two`. The
  source has only the two upper bounds.
* Restated: `Step17.renamed` (the source's `Step17.rename`) is data;
  `Step17.renamed_obstructedM1` states that it keeps the M1 status, which is what
  `Reach17.rename` needs. `loopFree_rename` is an iff. The four commutations are one
  statement, `rename_commutes`.
* Names: `obstructedM1`, `obstructedM2`, `unobstructed` are written `ObstructedM1`,
  `ObstructedM2`, `Unobstructed`. `loopy_m1_allows` and `loopy_m2_obstructs` are the two
  halves of `loopy_disagree`. `Step17.no_xrx_of_unobstructed` is `Step17.loopFree_out` read
  through `loopFree_iff_not_hasXrx`. `add_ara_reach`, `add_ara_hasXrx` and
  `add_ara_not_unobstructed` are conjuncts of `refusal_does_not_enter`;
  `perform_first_givenA`, `perform_first_intermediate_has_xrx`,
  `perform_first_not_a_base_step` and `mergedA_hasXrx` are conjuncts of
  `perform_first_givenA` (the source's `perform_first_givenA`, two changes along the
  performed route, is its conjunct `ReachAll givenA oneTerm 2`). `identify_givenA_eq` and
  `identify_givenB_eq` are `identify_given_eq`; the source's `arb_not_gone` is the first
  two conjuncts of `arb_not_gone` here; `names_merged_with_loop` is `identify_given_eq`
  with the conjunct `HasXrx oneLoop` of `perform_first_givenA`, the two names of `oneLoop`
  being the same term; `rename_addTerm` and `rename_addAssertion` are conjuncts of
  `rename_commutes`; `added_cleared` and `added_oneTerm` are conjuncts of
  `additions_diverge`. From the base files: `St.Legal` is `LoopFree`, `Step.costA_le` and
  `Step.costB_le` are `Step17.costA_le` and `Step17.costB_le`, `Reach.arb_gone_for_good` is
  `Reach17.arb_gone`, `givenA_to_oneTerm` is `reach_oneTerm`, and
  `remove_obstruction_first_or_last` is `remove_first_eq_perform_first`; the base
  `fewest_changes_lower_A` and `fewest_changes_lower_B` are stated over a base step relation
  Omega does not have and are carried only in their `Reach17` form. The `Reach17.*`
  invariants follow from the `ReachAll.*` ones by `Reach17.toReachAll` and are not restated.

## Not carried

* The base-step embedding (`Step.toStep17`, `Step.unobstructed17`, `Step17.toStep`,
  `Reach.toReach17`, `Reach17.toReach`): Omega has no base `Step` on this carrier, so there
  is nothing to embed. `Reach17` plays the role of the base sequences here.
* Attainment of the cost bound for every target (`fewest_changes17_A`,
  `fewest_changes17_B`): OWED.
* `order-invariance-20` (`evidence/twentieth/summary.json`) and
  `named-round-equals-cost-18` (`evidence/eighteenth/summary.json`): computed checks of the
  source, not Lean statements; not carried.

## Negative fixtures

* `loopy_disagree`: loop-freeness is needed in `m1_iff_m2_of_loopFree`,
  `hasXrx_identify_iff` and `Step17.loopFree_out`.
* `perform_first_givenA`: `Unobstructed` is needed in `Step17.loopFree_out`, and
  `¬ HasXrx t` is needed in `merged_needs_two`.
* `cost_bound_fails_A`, `cost_bound_fails_B`: `Unobstructed` is needed in
  `Step17.costA_le`, `Step17.costB_le`.
* `remove_first_needs_loopFree`: loop-freeness is needed in
  `remove_first_eq_perform_first`.
* `arb_not_gone`: `Reach17` cannot be widened to `ReachAll` in `Reach17.arb_gone`.
* `rename_needs_injective`: injectivity is needed for `loopFree_rename`, `rename_remove`
  and `rename_identify`. `rename_succ_fixture` gives an injective instance.
* `fewest_cleared`: `t.a = t.b` is needed in `merged_needs_two`.
* `fewest_depends_on_listing`: `FewestChanges` is a property of a listing; it is not kept
  when the same terms are listed in another order.
-/

namespace WitnessedDifference.ObstructionReadings

open WitnessedDifference.IdentificationObstruction (Legal Image merge)

/-! ## States -/

/-- A state: the listed terms, the listed asserted pairs, and the terms named `a` and `b`. -/
structure St where
  T : List Nat
  A : List (Nat × Nat)
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

/-- One pass that keeps one copy of each listed pair. -/
def dedup : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | p :: l => if p ∈ dedup l then dedup l else p :: dedup l

theorem mem_dedup {p : Nat × Nat} {l : List (Nat × Nat)} : p ∈ dedup l ↔ p ∈ l := by
  induction l with
  | nil => exact Iff.rfl
  | cons q l ih =>
    have e : dedup (q :: l) = if q ∈ dedup l then dedup l else q :: dedup l := rfl
    rw [e]
    by_cases hq : q ∈ dedup l
    · rw [if_pos hq, List.mem_cons, ih]
      constructor
      · exact Or.inr
      · rintro (rfl | h)
        · exact ih.1 hq
        · exact h
    · rw [if_neg hq, List.mem_cons, List.mem_cons, ih]

theorem dedup_nodup (l : List (Nat × Nat)) : (dedup l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons q l ih =>
    have e : dedup (q :: l) = if q ∈ dedup l then dedup l else q :: dedup l := rfl
    rw [e]
    by_cases hq : q ∈ dedup l
    · rw [if_pos hq]
      exact ih
    · rw [if_neg hq]
      exact List.nodup_cons.2 ⟨hq, ih⟩

/-- Keeping one copy changes nothing in a listing that has no repeats. -/
theorem dedup_of_nodup {l : List (Nat × Nat)} (h : l.Nodup) : dedup l = l := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    obtain ⟨hq, hl⟩ := List.nodup_cons.1 h
    have e : dedup (q :: l) = if q ∈ dedup l then dedup l else q :: dedup l := rfl
    rw [e, if_neg (fun h' => hq (mem_dedup.1 h')), ih hl]

/-- Keeping one copy twice is keeping one copy once. -/
theorem dedup_idem (l : List (Nat × Nat)) : dedup (dedup l) = dedup l :=
  dedup_of_nodup (dedup_nodup l)

theorem length_dedup_le (l : List (Nat × Nat)) : (dedup l).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons q l ih =>
    have e : dedup (q :: l) = if q ∈ dedup l then dedup l else q :: dedup l := rfl
    rw [e]
    by_cases hq : q ∈ dedup l
    · rw [if_pos hq]
      exact Nat.le_succ_of_le ih
    · rw [if_neg hq]
      exact Nat.succ_le_succ ih

/-- Keeping one copy commutes with a one-to-one rewriting of the pairs. -/
theorem dedup_map {f : Nat × Nat → Nat × Nat} (hf : Function.Injective f)
    (l : List (Nat × Nat)) : dedup (l.map f) = (dedup l).map f := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    have hmem : f q ∈ dedup (l.map f) ↔ q ∈ dedup l := by
      rw [ih, List.mem_map]
      constructor
      · rintro ⟨r, hr, he⟩
        exact hf he ▸ hr
      · intro h
        exact ⟨q, h, rfl⟩
    have e : dedup (q :: l) = if q ∈ dedup l then dedup l else q :: dedup l := rfl
    have e' : dedup ((q :: l).map f) =
        if f q ∈ dedup (l.map f) then dedup (l.map f) else f q :: dedup (l.map f) := rfl
    rw [e, e']
    by_cases hq : q ∈ dedup l
    · rw [if_pos hq, if_pos (hmem.2 hq), ih]
    · rw [if_neg hq, if_neg (fun h => hq (hmem.1 h)), ih]
      rfl

/-- Keeping one copy commutes with dropping the pairs that fail a test. -/
theorem dedup_filter (c : Nat × Nat → Bool) (l : List (Nat × Nat)) :
    dedup (l.filter c) = (dedup l).filter c := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    have e : dedup (q :: l) = if q ∈ dedup l then dedup l else q :: dedup l := rfl
    by_cases hc : c q = true
    · rw [List.filter_cons, if_pos hc, e]
      have e' : dedup (q :: l.filter c) =
          if q ∈ dedup (l.filter c) then dedup (l.filter c) else q :: dedup (l.filter c) := rfl
      rw [e']
      by_cases hq : q ∈ dedup l
      · have hq' : q ∈ dedup (l.filter c) := by
          rw [ih]
          exact List.mem_filter.2 ⟨hq, hc⟩
        rw [if_pos hq, if_pos hq', ih]
      · have hq' : q ∉ dedup (l.filter c) := by
          rw [ih]
          exact fun h => hq (List.mem_filter.1 h).1
        rw [if_neg hq, if_neg hq', List.filter_cons, if_pos hc, ih]
    · rw [List.filter_cons, if_neg hc, ih, e]
      by_cases hq : q ∈ dedup l
      · rw [if_pos hq]
      · rw [if_neg hq, List.filter_cons, if_neg hc]

theorem nodup_filter {α : Type} (c : α → Bool) {l : List α} (h : l.Nodup) :
    (l.filter c).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.nodup_cons.1 h
    rw [List.filter_cons]
    by_cases hc : c x = true
    · rw [if_pos hc]
      exact List.nodup_cons.2 ⟨fun hm => hx (List.mem_filter.1 hm).1, ih hl⟩
    · rw [if_neg hc]
      exact ih hl

/-- Where a pair goes when `u` and `v` are identified (`merge` of DER-87 on both ends). -/
def mergePair (u v : Nat) (p : Nat × Nat) : Nat × Nat := (merge u v p.1, merge u v p.2)

namespace St

/-- `x r y` is asserted. -/
def Asserts (s : St) (x y : Nat) : Prop := (x, y) ∈ s.A

/-- Adding a term. -/
def addTerm (s : St) (t : Nat) : St := ⟨t :: s.T, s.A, s.a, s.b⟩

/-- Adding an assertion. -/
def addAssertion (s : St) (x y : Nat) : St := ⟨s.T, (x, y) :: s.A, s.a, s.b⟩

/-- Removing an assertion. -/
def remove (s : St) (p : Nat × Nat) : St :=
  ⟨s.T, s.A.filter (fun q => decide (q ≠ p)), s.a, s.b⟩

/-- Identifying `u` and `v`: `v` is written `u` in every assertion, one copy of each
resulting pair is kept, and the names follow. -/
def identify (s : St) (u v : Nat) : St :=
  ⟨s.T.filter (fun x => decide (x ≠ v)), dedup (s.A.map (mergePair u v)),
    merge u v s.a, merge u v s.b⟩

/-- Listed terms plus listed assertions. -/
def size (s : St) : Nat := s.T.length + s.A.length

/-- Assertions are between terms that are there, and the names are on terms that are there. -/
def WF (s : St) : Prop := (∀ p ∈ s.A, p.1 ∈ s.T ∧ p.2 ∈ s.T) ∧ s.a ∈ s.T ∧ s.b ∈ s.T

/-- No term and no asserted pair is listed twice. -/
def Nodup (s : St) : Prop := s.T.Nodup ∧ s.A.Nodup

end St

/-- No `x r x` is asserted: `Legal` of DER-87 read on the asserted pairs. It is a predicate
of the state, not a given. -/
def LoopFree (s : St) : Prop := Legal s.Asserts

/-- Some `x r x` is asserted. -/
def HasXrx (s : St) : Prop := ∃ x, (x, x) ∈ s.A

/-- Some `x r x` is asserted exactly when the Boolean search through the listed pairs
finds one. -/
theorem hasXrx_iff_any (s : St) :
    HasXrx s ↔ s.A.any (fun p => decide (p.1 = p.2)) = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(x, x), hx, decide_eq_true rfl⟩
  · rintro ⟨⟨x, y⟩, hp, he⟩
    have hxy : x = y := of_decide_eq_true he
    exact ⟨x, hxy ▸ hp⟩

instance (s : St) : Decidable (HasXrx s) := decidable_of_iff _ (hasXrx_iff_any s).symm

/-- Some `x r x` is asserted exactly when the state is not loop-free. The direction from
right to left is a finite search, so no excluded middle is used. -/
theorem hasXrx_iff_not_loopFree (s : St) : HasXrx s ↔ ¬ LoopFree s := by
  constructor
  · rintro ⟨x, hx⟩ h
    exact h x hx
  · intro h
    cases hb : s.A.any (fun p => decide (p.1 = p.2)) with
    | true => exact (hasXrx_iff_any s).2 hb
    | false =>
      refine absurd (fun x hx => ?_) h
      have := (hasXrx_iff_any s).1 ⟨x, hx⟩
      rw [hb] at this
      exact Bool.noConfusion this

/-- Loop-free exactly when no `x r x` is asserted (no excluded middle in either direction). -/
theorem loopFree_iff_not_hasXrx (s : St) : LoopFree s ↔ ¬ HasXrx s :=
  ⟨fun h ⟨x, hx⟩ => h x hx, fun h x hx => h ⟨x, hx⟩⟩

instance (s : St) : Decidable (LoopFree s) :=
  decidable_of_iff _ (loopFree_iff_not_hasXrx s).symm

/-- What is asserted after an identification is the `Image` (DER-87) of what was asserted
under the identification map. -/
theorem mem_identify {s : St} {u v x y : Nat} :
    (x, y) ∈ (s.identify u v).A ↔ Image (merge u v) s.Asserts x y := by
  show (x, y) ∈ dedup (s.A.map (mergePair u v)) ↔ _
  rw [mem_dedup, List.mem_map]
  constructor
  · rintro ⟨⟨p, q⟩, hp, he⟩
    exact ⟨p, q, congrArg Prod.fst he, congrArg Prod.snd he, hp⟩
  · rintro ⟨p, q, hx, hy, hp⟩
    exact ⟨(p, q), hp, by rw [← hx, ← hy]; rfl⟩

/-! ## Changes with no ban on `x r x`, and the two readings of "obstructed" -/

/-- One change. The new term is new, the added assertion is new and between terms that are
there, the removed assertion is asserted, and the identified terms are two terms that are
there. Adding `x r x`, and identifying two related terms, are included.

A `Type`, not a `Prop`: `ObstructedM1` tells the constructors apart. -/
inductive Step17 (s : St) : St → Type
  | addTerm (t : Nat) (ht : t ∉ s.T) : Step17 s (s.addTerm t)
  | addAssertion (x y : Nat) (hx : x ∈ s.T) (hy : y ∈ s.T) (hnew : (x, y) ∉ s.A) :
      Step17 s (s.addAssertion x y)
  | remove (p : Nat × Nat) (hp : p ∈ s.A) : Step17 s (s.remove p)
  | identify (u v : Nat) (hu : u ∈ s.T) (hv : v ∈ s.T) (huv : u ≠ v) :
      Step17 s (s.identify u v)

/-- M1, the local cause: the change adds `x r x`, or identifies two terms asserted one way
or the other. A loop that is already there does not M1-obstruct an unrelated change. -/
def Step17.ObstructedM1 {s : St} : {s' : St} → Step17 s s' → Prop
  | _, .addTerm _ _ => False
  | _, .addAssertion x y _ _ _ => x = y
  | _, .remove _ _ => False
  | _, .identify u v _ _ _ => (u, v) ∈ s.A ∨ (v, u) ∈ s.A

/-- M2, the outcome: the resulting state asserts some `x r x`. -/
def Step17.ObstructedM2 {s s' : St} (_st : Step17 s s') : Prop := HasXrx s'

/-- The change is not obstructed in the sense of M1. -/
def Step17.Unobstructed {s s' : St} (st : Step17 s s') : Prop := ¬ st.ObstructedM1

/-- Adding `x r x` leaves `x r x` asserted, whatever the state was. -/
theorem adding_xrx_obstructed (s : St) (x : Nat) : HasXrx (s.addAssertion x x) :=
  ⟨x, List.mem_cons_self⟩

/-- On a loop-free state, identifying `u` and `v` leaves some `x r x` asserted exactly when
`u r v` or `v r u` is asserted. This is `identification_obstructed_iff` of DER-87 read on
the listed pairs; no side-condition on `u`, `v` is used. -/
theorem hasXrx_identify_iff {s : St} (hs : LoopFree s) (u v : Nat) :
    HasXrx (s.identify u v) ↔ ((u, v) ∈ s.A ∨ (v, u) ∈ s.A) := by
  have h := IdentificationObstruction.identification_obstructed_iff hs u v
  constructor
  · rintro ⟨w, hw⟩
    exact h.1 ⟨w, mem_identify.1 hw⟩
  · intro hm
    obtain ⟨w, hw⟩ := h.2 hm
    exact ⟨w, mem_identify.2 hw⟩

/-- Every M1-obstructed change is M2-obstructed, on every state. -/
theorem m1_imp_m2 {s s' : St} (st : Step17 s s') : st.ObstructedM1 → st.ObstructedM2 := by
  cases st with
  | addTerm t ht => exact False.elim
  | addAssertion x y hx hy hnew =>
    intro (hxy : x = y)
    exact ⟨x, hxy ▸ List.mem_cons_self⟩
  | remove p hp => exact False.elim
  | identify u v hu hv huv =>
    intro (hm : (u, v) ∈ s.A ∨ (v, u) ∈ s.A)
    refine ⟨u, mem_identify.2 ?_⟩
    rcases hm with h | h
    · exact ⟨u, v, IdentificationObstruction.merge_self_left u v,
        IdentificationObstruction.merge_self_right u v, h⟩
    · exact ⟨v, u, IdentificationObstruction.merge_self_right u v,
        IdentificationObstruction.merge_self_left u v, h⟩

/-- On a loop-free state, M1 and M2 name the same changes. -/
theorem m1_iff_m2_of_loopFree {s s' : St} (st : Step17 s s') (hs : LoopFree s) :
    st.ObstructedM1 ↔ st.ObstructedM2 := by
  refine ⟨m1_imp_m2 st, ?_⟩
  cases st with
  | addTerm t ht => exact fun ⟨x, hx⟩ => hs x hx
  | addAssertion x y hx hy hnew =>
    rintro ⟨w, hw⟩
    rcases List.mem_cons.1 hw with e | h
    · exact (congrArg Prod.fst e).symm.trans (congrArg Prod.snd e)
    · exact absurd h (hs w)
  | remove p hp => exact fun ⟨x, hx⟩ => hs x (List.mem_filter.1 hx).1
  | identify u v hu hv huv => exact (hasXrx_identify_iff hs u v).1

/-- A state that already asserts `0 r 0`: terms `0, 1, 2`, nothing between `1` and `2`. -/
def loopyWitness : St := ⟨[0, 1, 2], [(0, 0)], 0, 1⟩

/-- Identifying `1` and `2` in `loopyWitness`. -/
def loopyIdentify : Step17 loopyWitness (loopyWitness.identify 1 2) :=
  Step17.identify 1 2 (by decide) (by decide) (by decide)

/-- Negative fixture: on a state that already has a loop the two readings disagree.
Identifying `1` and `2` is not M1-obstructed (nothing is asserted between them) and is
M2-obstructed (`0 r 0` is still asserted afterwards). -/
theorem loopy_disagree :
    HasXrx loopyWitness ∧ ¬ loopyIdentify.ObstructedM1 ∧ loopyIdentify.ObstructedM2 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro (h : (1, 2) ∈ loopyWitness.A ∨ (2, 1) ∈ loopyWitness.A)
    revert h
    decide
  · show HasXrx (loopyWitness.identify 1 2)
    decide

/-! ## What every change keeps -/

/-- A change that is not M1-obstructed keeps a loop-free state loop-free. -/
theorem Step17.loopFree_out {s s' : St} (st : Step17 s s') (hs : LoopFree s)
    (hu : st.Unobstructed) : LoopFree s' :=
  (loopFree_iff_not_hasXrx s').2 fun hx => hu ((m1_iff_m2_of_loopFree st hs).2 hx)

theorem merge_mem_filter {T : List Nat} {u v x : Nat} (hu : u ∈ T) (huv : u ≠ v) (hx : x ∈ T) :
    merge u v x ∈ T.filter (fun y => decide (y ≠ v)) := by
  unfold merge
  by_cases hxv : x = v
  · rw [if_pos hxv]
    exact List.mem_filter.2 ⟨hu, decide_eq_true huv⟩
  · rw [if_neg hxv]
    exact List.mem_filter.2 ⟨hx, decide_eq_true hxv⟩

/-- Every change, obstructed or not, keeps assertions between terms that are there and the
names on terms that are there. -/
theorem Step17.wf {s s' : St} (st : Step17 s s') (hs : s.WF) : s'.WF := by
  obtain ⟨hA, ha, hb⟩ := hs
  cases st with
  | addTerm t ht =>
    exact ⟨fun p hp => ⟨List.mem_cons_of_mem _ (hA p hp).1, List.mem_cons_of_mem _ (hA p hp).2⟩,
      List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb⟩
  | addAssertion x y hx hy hnew =>
    refine ⟨fun p hp => ?_, ha, hb⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨hx, hy⟩
    · exact hA p hp
  | remove p hp => exact ⟨fun q hq => hA q (List.mem_filter.1 hq).1, ha, hb⟩
  | identify u v hu hv huv =>
    refine ⟨fun p hp => ?_, merge_mem_filter hu huv ha, merge_mem_filter hu huv hb⟩
    obtain ⟨x, y, hx, hy, hxy⟩ := mem_identify.1 (show (p.1, p.2) ∈ (s.identify u v).A from hp)
    exact ⟨hx ▸ merge_mem_filter hu huv (hA _ hxy).1, hy ▸ merge_mem_filter hu huv (hA _ hxy).2⟩

/-- Every change keeps at least one term. -/
theorem Step17.nonempty {s s' : St} (st : Step17 s s') (hs : s.T ≠ []) : s'.T ≠ [] := by
  cases st with
  | addTerm t ht => exact List.cons_ne_nil _ _
  | addAssertion x y hx hy hnew => exact hs
  | remove p hp => exact hs
  | identify u v hu hv huv =>
    exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hu, decide_eq_true huv⟩)

/-- Once the two names are on one term, every change leaves them on one term. -/
theorem Step17.names_stay_merged {s s' : St} (st : Step17 s s') (hab : s.a = s.b) :
    s'.a = s'.b := by
  cases st with
  | addTerm t ht => exact hab
  | addAssertion x y hx hy hnew => exact hab
  | remove p hp => exact hab
  | identify u v hu hv huv => exact congrArg (merge u v) hab

/-- Every change keeps the listings free of repeats, so `St.size` goes on counting terms and
asserted pairs. -/
theorem Step17.nodup {s s' : St} (st : Step17 s s') (hs : s.Nodup) : s'.Nodup := by
  obtain ⟨hT, hA⟩ := hs
  cases st with
  | addTerm t ht => exact ⟨List.nodup_cons.2 ⟨ht, hT⟩, hA⟩
  | addAssertion x y hx hy hnew => exact ⟨hT, List.nodup_cons.2 ⟨hnew, hA⟩⟩
  | remove p hp => exact ⟨hT, nodup_filter _ hA⟩
  | identify u v hu hv huv => exact ⟨nodup_filter _ hT, dedup_nodup _⟩

/-! ## Sequences of changes -/

/-- `Reach17 s t n`: `t` is reached from `s` by `n` changes none of which is M1-obstructed
(every obstructed change is refused). -/
inductive Reach17 (s : St) : St → Nat → Prop
  | refl : Reach17 s s 0
  | step {t u : St} {n : Nat} : Reach17 s t n → (st : Step17 t u) → st.Unobstructed →
      Reach17 s u (n + 1)

/-- `ReachAll s t n`: `t` is reached from `s` by `n` changes, obstructed or not (every
change is performed). -/
inductive ReachAll (s : St) : St → Nat → Prop
  | refl : ReachAll s s 0
  | step {t u : St} {n : Nat} : ReachAll s t n → Step17 t u → ReachAll s u (n + 1)

/-- An unobstructed sequence is a sequence. -/
theorem Reach17.toReachAll {s t : St} {n : Nat} (h : Reach17 s t n) : ReachAll s t n := by
  induction h with
  | refl => exact ReachAll.refl
  | step _ st _ ih => exact ReachAll.step ih st

/-- Unobstructed sequences keep a loop-free state loop-free. -/
theorem Reach17.loopFree {s t : St} {n : Nat} (h : Reach17 s t n) (hs : LoopFree s) :
    LoopFree t := by
  induction h with
  | refl => exact hs
  | step _ st hu ih => exact st.loopFree_out ih hu

theorem ReachAll.wf {s t : St} {n : Nat} (h : ReachAll s t n) (hs : s.WF) : t.WF := by
  induction h with
  | refl => exact hs
  | step _ st ih => exact st.wf ih

theorem ReachAll.nonempty {s t : St} {n : Nat} (h : ReachAll s t n) (hs : s.T ≠ []) :
    t.T ≠ [] := by
  induction h with
  | refl => exact hs
  | step _ st ih => exact st.nonempty ih

theorem ReachAll.names_stay_merged {s t : St} {n : Nat} (h : ReachAll s t n)
    (hab : s.a = s.b) : t.a = t.b := by
  induction h with
  | refl => exact hab
  | step _ st ih => exact st.names_stay_merged ih

theorem ReachAll.nodup {s t : St} {n : Nat} (h : ReachAll s t n) (hs : s.Nodup) : t.Nodup := by
  induction h with
  | refl => exact hs
  | step _ st ih => exact st.nodup ih

/-- A sequence of no changes ends where it starts. -/
theorem ReachAll.zero_eq {s t : St} (h : ReachAll s t 0) : t = s := by
  cases h
  rfl

/-- A sequence of one change is one change. -/
theorem ReachAll.one_step {s t : St} (h : ReachAll s t 1) : Nonempty (Step17 s t) := by
  cases h with
  | step r st =>
    cases r
    exact ⟨st⟩

/-! ## What is given, refusing and performing -/

/-- What is given, `b r a` not asserted: terms `a = 0`, `b = 1`; `a r b`. -/
def givenA : St := ⟨[0, 1], [(0, 1)], 0, 1⟩

/-- What is given, `b r a` asserted: terms `a = 0`, `b = 1`; `a r b`, `b r a`. -/
def givenB : St := ⟨[0, 1], [(0, 1), (1, 0)], 0, 1⟩

/-- The one-term state asserting `a r a`, both names on that term. -/
def oneLoop : St := ⟨[0], [(0, 0)], 0, 0⟩

/-- One term, nothing asserted, both names on that term. -/
def oneTerm : St := ⟨[0], [], 0, 0⟩

/-- What is given with `a r b` removed. -/
def cleared : St := ⟨[0, 1], [], 0, 1⟩

/-- The two givens are loop-free, well-formed and listed without repeats, so the
hypotheses used below are inhabited. -/
theorem given_fixture :
    LoopFree givenA ∧ givenA.WF ∧ givenA.Nodup ∧ LoopFree givenB ∧ givenB.WF ∧ givenB.Nodup := by
  refine ⟨by decide, ⟨?_, by decide, by decide⟩, ⟨by decide, by decide⟩, by decide,
    ⟨?_, by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · intro p hp
    revert p
    decide
  · intro p hp
    revert p
    decide

/-- Refusing: no unobstructed sequence from `givenA`, of any length, reaches a state that
asserts some `x r x`. -/
theorem no_xrx_unobstructed {t : St} {n : Nat} (h : Reach17 givenA t n) : ¬ HasXrx t :=
  (loopFree_iff_not_hasXrx t).1 (h.loopFree given_fixture.1)

/-- Identifying `a` and `b` in `givenA`. -/
def identifyGivenA : Step17 givenA oneLoop :=
  Step17.identify 0 1 (by decide) (by decide) (by decide)

/-- Identifying `a` and `b` in `givenB`. -/
def identifyGivenB : Step17 givenB oneLoop :=
  Step17.identify 0 1 (by decide) (by decide) (by decide)

/-- Adding `a r a` to `givenA`. -/
def addAra : Step17 givenA (givenA.addAssertion 0 0) :=
  Step17.addAssertion 0 0 (by decide) (by decide) (by decide)

/-- Removing `a r b` from `givenA`. -/
def removeArb : Step17 givenA cleared := Step17.remove (0, 1) (by decide)

/-- Identifying `a` and `b` once nothing is asserted between them. -/
def identifyCleared : Step17 cleared oneTerm :=
  Step17.identify 0 1 (by decide) (by decide) (by decide)

/-- Removing `a r a` from `oneLoop`. -/
def removeAra : Step17 oneLoop oneTerm := Step17.remove (0, 0) (by decide)

/-- Identifying `a` and `b` in either given gives the one-term state asserting `a r a`. -/
theorem identify_given_eq : givenA.identify 0 1 = oneLoop ∧ givenB.identify 0 1 = oneLoop := by
  decide

/-- Removing `a r b` is one unobstructed change. -/
theorem reach_cleared : Reach17 givenA cleared 1 :=
  Reach17.step Reach17.refl removeArb (fun h => h)

/-- Removing `a r b` and then identifying `a` and `b`: two unobstructed changes. -/
theorem reach_oneTerm : Reach17 givenA oneTerm 2 :=
  Reach17.step reach_cleared identifyCleared
    (fun (h : (0, 1) ∈ cleared.A ∨ (1, 0) ∈ cleared.A) => by revert h; decide)

/-- Adding `a r a` is M1-obstructed; performed, it is one change whose outcome asserts
`a r a`; refused, its outcome is not reached by any unobstructed sequence. -/
theorem refusal_does_not_enter :
    addAra.ObstructedM1 ∧ ReachAll givenA (givenA.addAssertion 0 0) 1 ∧
      HasXrx (givenA.addAssertion 0 0) ∧ ∀ n, ¬ Reach17 givenA (givenA.addAssertion 0 0) n :=
  ⟨rfl, ReachAll.step ReachAll.refl addAra, adding_xrx_obstructed givenA 0,
    fun _ h => no_xrx_unobstructed h (adding_xrx_obstructed givenA 0)⟩

/-- Performing first. Identifying `a` and `b` in `givenA` is M1-obstructed; performed, it is
one change to `oneLoop`, which asserts `a r a` and is reached by no unobstructed sequence;
one removal from `oneLoop` gives `oneTerm`, so performing first reaches `oneTerm` by two
changes (the source's composite statement). Removing first reaches the same `oneTerm` by two
unobstructed changes. The two routes share their endpoint and their length, and differ in
whether the state in between asserts some `x r x`. -/
theorem perform_first_givenA :
    identifyGivenA.ObstructedM1 ∧ ReachAll givenA oneLoop 1 ∧ HasXrx oneLoop ∧
      (∀ n, ¬ Reach17 givenA oneLoop n) ∧ Nonempty (Step17 oneLoop oneTerm) ∧
      ReachAll givenA oneTerm 2 ∧ Reach17 givenA oneTerm 2 :=
  ⟨Or.inl (by decide), ReachAll.step ReachAll.refl identifyGivenA, by decide,
    fun _ h => no_xrx_unobstructed h (by decide), ⟨removeAra⟩,
    ReachAll.step (ReachAll.step ReachAll.refl identifyGivenA) removeAra, reach_oneTerm⟩

theorem merge_eq_left_iff (u v x : Nat) : merge u v x = u ↔ (x = u ∨ x = v) := by
  unfold merge
  by_cases h : x = v
  · rw [if_pos h]
    exact ⟨fun _ => Or.inr h, fun _ => rfl⟩
  · rw [if_neg h]
    exact ⟨Or.inl, fun h' => h'.resolve_right h⟩

/-- On a loop-free state, removing what is asserted between `u` and `v` and then
identifying them gives the same state as identifying them first and then removing `u r u`.
The equality is silent about the state in between; see `perform_first_givenA`. -/
theorem remove_first_eq_perform_first {s : St} (hs : LoopFree s) (u v : Nat) :
    ((s.remove (u, v)).remove (v, u)).identify u v = (s.identify u v).remove (u, u) := by
  have hA : dedup (((s.A.filter (fun q => decide (q ≠ (u, v)))).filter
        (fun q => decide (q ≠ (v, u)))).map (mergePair u v)) =
      (dedup (s.A.map (mergePair u v))).filter (fun q => decide (q ≠ (u, u))) := by
    rw [← dedup_filter, List.filter_map, List.filter_filter]
    congr 2
    apply List.filter_congr
    rintro ⟨x, y⟩ hq
    have hxy : x ≠ y := fun e => hs y (e ▸ hq)
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Function.comp]
    constructor
    · rintro ⟨h1, h2⟩ he
      have hx := (merge_eq_left_iff u v x).1 (congrArg Prod.fst he)
      have hy := (merge_eq_left_iff u v y).1 (congrArg Prod.snd he)
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hxy rfl
      · exact h2 rfl
      · exact h1 rfl
      · exact hxy rfl
    · intro hne
      refine ⟨fun e => hne ?_, fun e => hne ?_⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact Prod.ext (IdentificationObstruction.merge_self_right _ _)
          (IdentificationObstruction.merge_self_left _ _)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact Prod.ext (IdentificationObstruction.merge_self_left _ _)
          (IdentificationObstruction.merge_self_right _ _)
  exact congrArg
    (fun A => (⟨s.T.filter (fun x => decide (x ≠ v)), A, merge u v s.a, merge u v s.b⟩ : St)) hA

/-- Negative fixture: without loop-freeness the two orders end at different states. On
`loopyWitness` the loop `0 r 0` survives remove-then-identify and is removed by
identify-then-remove. -/
theorem remove_first_needs_loopFree :
    ((loopyWitness.remove (0, 1)).remove (1, 0)).identify 0 1 ≠
      (loopyWitness.identify 0 1).remove (0, 0) := by decide

/-! ## The cost bound: kept by refusing, broken by performing -/

/-- `1` if `x r y` is not asserted, `0` if it is. -/
def miss (s : St) (x y : Nat) : Nat := if (x, y) ∈ s.A then 0 else 1

/-- Destroyed givens when what was given is `a r b` alone: `2` once the names are on one
term, otherwise `1` if `a r b` is no longer asserted. -/
def lostA (s : St) : Nat := if s.a = s.b then 2 else miss s s.a s.b

/-- Destroyed givens when `a r b` and `b r a` were given. -/
def lostB (s : St) : Nat := if s.a = s.b then 3 else miss s s.a s.b + miss s s.b s.a

/-- Size plus two for each destroyed given (`b r a` not given). -/
def costA (s : St) : Nat := s.size + 2 * lostA s

/-- Size plus two for each destroyed given (`b r a` given). -/
def costB (s : St) : Nat := s.size + 2 * lostB s

theorem miss_le_one (s : St) (x y : Nat) : miss s x y ≤ 1 := by
  unfold miss
  by_cases h : (x, y) ∈ s.A
  · rw [if_pos h]
    exact Nat.zero_le 1
  · rw [if_neg h]
    exact Nat.le_refl 1

theorem miss_of_mem {s : St} {x y : Nat} (h : (x, y) ∈ s.A) : miss s x y = 0 := if_pos h

/-- Asserting more destroys nothing. -/
theorem miss_le_of_subset {s s' : St} (h : ∀ p ∈ s.A, p ∈ s'.A) (x y : Nat) :
    miss s' x y ≤ miss s x y := by
  by_cases hm : (x, y) ∈ s.A
  · rw [miss_of_mem hm, miss_of_mem (h _ hm)]
    exact Nat.le_refl 0
  · have h1 : miss s x y = 1 := if_neg hm
    rw [h1]
    exact miss_le_one s' x y

/-- Removing another assertion leaves `x r y` as it was. -/
theorem miss_remove_of_ne {s : St} {p : Nat × Nat} {x y : Nat} (h : (x, y) ≠ p) :
    miss (s.remove p) x y = miss s x y := by
  have hiff : (x, y) ∈ (s.remove p).A ↔ (x, y) ∈ s.A :=
    ⟨fun hm => (List.mem_filter.1 hm).1, fun hm => List.mem_filter.2 ⟨hm, decide_eq_true h⟩⟩
  unfold miss
  by_cases hm : (x, y) ∈ s.A
  · rw [if_pos hm, if_pos (hiff.2 hm)]
  · rw [if_neg hm, if_neg (fun h' => hm (hiff.1 h'))]

/-- What is asserted stays asserted, between the rewritten terms, after an identification. -/
theorem miss_identify {s : St} {u v x y : Nat} (h : (x, y) ∈ s.A) :
    miss (s.identify u v) (merge u v x) (merge u v y) = 0 :=
  miss_of_mem (mem_identify.2 ⟨x, y, rfl, rfl, h⟩)

/-- An identification of two terms with nothing asserted between them keeps the two ends
of an asserted pair of different terms apart. -/
theorem identify_keeps_apart {s : St} {u v x y : Nat} (h1 : (u, v) ∉ s.A) (h2 : (v, u) ∉ s.A)
    (hxy : x ≠ y) (hm : (x, y) ∈ s.A) : merge u v x ≠ merge u v y := by
  intro h
  rcases IdentificationObstruction.merge_eq_merge hxy h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h1 hm
  · exact h2 hm

/-- Removing an asserted pair lowers the size. -/
theorem size_remove {s : St} {p : Nat × Nat} (hp : p ∈ s.A) : (s.remove p).size + 1 ≤ s.size := by
  have h : (s.A.filter (fun q => decide (q ≠ p))).length < s.A.length :=
    List.length_filter_lt_length_iff_exists.2 ⟨p, hp, by simp⟩
  show s.T.length + (s.A.filter (fun q => decide (q ≠ p))).length + 1 ≤ s.T.length + s.A.length
  omega

/-- Identifying onto a term that is there lowers the size. -/
theorem size_identify {s : St} {u v : Nat} (hv : v ∈ s.T) :
    (s.identify u v).size + 1 ≤ s.size := by
  have h1 : (s.T.filter (fun x => decide (x ≠ v))).length < s.T.length :=
    List.length_filter_lt_length_iff_exists.2 ⟨v, hv, by simp⟩
  have h2 : (dedup (s.A.map (mergePair u v))).length ≤ s.A.length := by
    have := length_dedup_le (s.A.map (mergePair u v))
    rwa [List.length_map] at this
  show (s.T.filter (fun x => decide (x ≠ v))).length + (dedup (s.A.map (mergePair u v))).length + 1
    ≤ s.T.length + s.A.length
  omega

/-- One change that is not M1-obstructed raises `costA` by at most one. No loop-freeness
of the state is used; the hypothesis is used only for identifications. -/
theorem Step17.costA_le {s s' : St} (st : Step17 s s') (hu : st.Unobstructed) :
    costA s' ≤ costA s + 1 := by
  show s'.size + 2 * lostA s' ≤ s.size + 2 * lostA s + 1
  cases st with
  | addTerm t ht =>
    show (s.T.length + 1 + s.A.length) + 2 * lostA s ≤ s.T.length + s.A.length + 2 * lostA s + 1
    omega
  | addAssertion x y hx hy hnew =>
    have hl : lostA (s.addAssertion x y) ≤ lostA s := by
      show (if s.a = s.b then 2 else miss (s.addAssertion x y) s.a s.b) ≤
        (if s.a = s.b then 2 else miss s s.a s.b)
      by_cases hab : s.a = s.b
      · rw [if_pos hab, if_pos hab]
        exact Nat.le_refl 2
      · rw [if_neg hab, if_neg hab]
        exact miss_le_of_subset (fun p hp => List.mem_cons_of_mem _ hp) _ _
    have hsz : (s.addAssertion x y).size = s.size + 1 := by
      show s.T.length + (s.A.length + 1) = s.T.length + s.A.length + 1
      omega
    omega
  | remove p hp =>
    have hl : lostA (s.remove p) ≤ lostA s + 1 := by
      show (if s.a = s.b then 2 else miss (s.remove p) s.a s.b) ≤
        (if s.a = s.b then 2 else miss s s.a s.b) + 1
      by_cases hab : s.a = s.b
      · rw [if_pos hab, if_pos hab]
        omega
      · rw [if_neg hab, if_neg hab]
        have := miss_le_one (s.remove p) s.a s.b
        omega
    have hsz := size_remove hp
    omega
  | identify u v hu' hv huv =>
    have h1 : (u, v) ∉ s.A := fun h => hu (Or.inl h)
    have h2 : (v, u) ∉ s.A := fun h => hu (Or.inr h)
    have hsz := size_identify (u := u) hv
    have hl : lostA (s.identify u v) ≤ lostA s + 1 := by
      show (if merge u v s.a = merge u v s.b then 2
          else miss (s.identify u v) (merge u v s.a) (merge u v s.b)) ≤
        (if s.a = s.b then 2 else miss s s.a s.b) + 1
      by_cases hab : s.a = s.b
      · rw [if_pos hab, if_pos (congrArg (merge u v) hab)]
        omega
      · rw [if_neg hab]
        by_cases hm : (s.a, s.b) ∈ s.A
        · rw [if_neg (identify_keeps_apart h1 h2 hab hm), miss_identify hm]
          omega
        · have e : miss s s.a s.b = 1 := if_neg hm
          have := miss_le_one (s.identify u v) (merge u v s.a) (merge u v s.b)
          rw [e]
          by_cases hmerge : merge u v s.a = merge u v s.b
          · rw [if_pos hmerge]
            omega
          · rw [if_neg hmerge]
            omega
    omega

/-- One change that is not M1-obstructed raises `costB` by at most one. -/
theorem Step17.costB_le {s s' : St} (st : Step17 s s') (hu : st.Unobstructed) :
    costB s' ≤ costB s + 1 := by
  show s'.size + 2 * lostB s' ≤ s.size + 2 * lostB s + 1
  cases st with
  | addTerm t ht =>
    show (s.T.length + 1 + s.A.length) + 2 * lostB s ≤ s.T.length + s.A.length + 2 * lostB s + 1
    omega
  | addAssertion x y hx hy hnew =>
    have hl : lostB (s.addAssertion x y) ≤ lostB s := by
      show (if s.a = s.b then 3
          else miss (s.addAssertion x y) s.a s.b + miss (s.addAssertion x y) s.b s.a) ≤
        (if s.a = s.b then 3 else miss s s.a s.b + miss s s.b s.a)
      by_cases hab : s.a = s.b
      · rw [if_pos hab, if_pos hab]
        exact Nat.le_refl 3
      · rw [if_neg hab, if_neg hab]
        exact Nat.add_le_add
          (miss_le_of_subset (fun p hp => List.mem_cons_of_mem _ hp) _ _)
          (miss_le_of_subset (fun p hp => List.mem_cons_of_mem _ hp) _ _)
    have hsz : (s.addAssertion x y).size = s.size + 1 := by
      show s.T.length + (s.A.length + 1) = s.T.length + s.A.length + 1
      omega
    omega
  | remove p hp =>
    have hl : lostB (s.remove p) ≤ lostB s + 1 := by
      show (if s.a = s.b then 3 else miss (s.remove p) s.a s.b + miss (s.remove p) s.b s.a) ≤
        (if s.a = s.b then 3 else miss s s.a s.b + miss s s.b s.a) + 1
      by_cases hab : s.a = s.b
      · rw [if_pos hab, if_pos hab]
        omega
      · rw [if_neg hab, if_neg hab]
        by_cases hpe : (s.a, s.b) = p
        · have hne : (s.b, s.a) ≠ p := fun h => hab (congrArg Prod.fst (hpe.trans h.symm))
          have e := miss_remove_of_ne (s := s) hne
          have := miss_le_one (s.remove p) s.a s.b
          omega
        · have e := miss_remove_of_ne (s := s) hpe
          have := miss_le_one (s.remove p) s.b s.a
          omega
    have hsz := size_remove hp
    omega
  | identify u v hu' hv huv =>
    have h1 : (u, v) ∉ s.A := fun h => hu (Or.inl h)
    have h2 : (v, u) ∉ s.A := fun h => hu (Or.inr h)
    have hsz := size_identify (u := u) hv
    have hl : lostB (s.identify u v) ≤ lostB s + 1 := by
      show (if merge u v s.a = merge u v s.b then 3
          else miss (s.identify u v) (merge u v s.a) (merge u v s.b) +
            miss (s.identify u v) (merge u v s.b) (merge u v s.a)) ≤
        (if s.a = s.b then 3 else miss s s.a s.b + miss s s.b s.a) + 1
      have b1 := miss_le_one (s.identify u v) (merge u v s.a) (merge u v s.b)
      have b2 := miss_le_one (s.identify u v) (merge u v s.b) (merge u v s.a)
      by_cases hab : s.a = s.b
      · rw [if_pos hab, if_pos (congrArg (merge u v) hab)]
        omega
      · rw [if_neg hab]
        by_cases hm : (s.a, s.b) ∈ s.A
        · rw [if_neg (identify_keeps_apart h1 h2 hab hm), miss_identify hm]
          by_cases hm' : (s.b, s.a) ∈ s.A
          · rw [miss_identify hm']
            omega
          · have e : miss s s.b s.a = 1 := if_neg hm'
            omega
        · have e : miss s s.a s.b = 1 := if_neg hm
          by_cases hm' : (s.b, s.a) ∈ s.A
          · have hne : merge u v s.a ≠ merge u v s.b := fun h =>
              identify_keeps_apart h1 h2 (fun h' => hab h'.symm) hm' h.symm
            rw [if_neg hne, miss_identify hm']
            omega
          · have e' : miss s s.b s.a = 1 := if_neg hm'
            by_cases hmerge : merge u v s.a = merge u v s.b
            · rw [if_pos hmerge]
              omega
            · rw [if_neg hmerge]
              omega
    omega

theorem Reach17.costA_le {s t : St} {n : Nat} (h : Reach17 s t n) : costA t ≤ costA s + n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ st hu ih =>
    have := st.costA_le hu
    omega

theorem Reach17.costB_le {s t : St} {n : Nat} (h : Reach17 s t n) : costB t ≤ costB s + n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ st hu ih =>
    have := st.costB_le hu
    omega

/-- Lower bound on the number of changes. Task: reach `t` from `givenA`. Comparison class:
sequences of changes none of which is M1-obstructed (`Reach17`). Cost measure: the number
of changes `n`. Bound: `costA t ≤ n + 3`, with `3 = costA givenA`. -/
theorem cost_lower_bound_A {t : St} {n : Nat} (h : Reach17 givenA t n) : costA t ≤ n + 3 := by
  have := h.costA_le
  have e : costA givenA = 3 := by decide
  omega

/-- Lower bound on the number of changes. Task: reach `t` from `givenB`. Comparison class:
`Reach17`. Cost measure: the number of changes `n`. Bound: `costB t ≤ n + 4`, with
`4 = costB givenB`. -/
theorem cost_lower_bound_B {t : St} {n : Nat} (h : Reach17 givenB t n) : costB t ≤ n + 4 := by
  have := h.costB_le
  have e : costB givenB = 4 := by decide
  omega

/-- Performing the obstructed identification breaks the bound of `cost_lower_bound_A` on
the larger class `ReachAll`: `oneLoop` is one change from `givenA`, its `costA` is `6`, and
`6 ≤ 1 + 3` is false. The change that breaks it is M1-obstructed, so it is also a
countermodel to `Step17.costA_le` without its hypothesis. -/
theorem cost_bound_fails_A :
    identifyGivenA.ObstructedM1 ∧ ReachAll givenA oneLoop 1 ∧ costA oneLoop = 6 ∧
      ¬ ∀ (t : St) (n : Nat), ReachAll givenA t n → costA t ≤ n + 3 := by
  have hr : ReachAll givenA oneLoop 1 := ReachAll.step ReachAll.refl identifyGivenA
  refine ⟨Or.inl (by decide), hr, by decide, fun h => ?_⟩
  have := h oneLoop 1 hr
  revert this
  decide

/-- The same on `givenB`: `costB oneLoop = 8`, and `8 ≤ 1 + 4` is false. -/
theorem cost_bound_fails_B :
    identifyGivenB.ObstructedM1 ∧ ReachAll givenB oneLoop 1 ∧ costB oneLoop = 8 ∧
      ¬ ∀ (t : St) (n : Nat), ReachAll givenB t n → costB t ≤ n + 4 := by
  have hr : ReachAll givenB oneLoop 1 := ReachAll.step ReachAll.refl identifyGivenB
  refine ⟨Or.inl (by decide), hr, by decide, fun h => ?_⟩
  have := h oneLoop 1 hr
  revert this
  decide

/-- The bound of `cost_lower_bound_A` is met with equality at `cleared` and at `oneTerm`. -/
theorem cost_bound_attained :
    Reach17 givenA cleared 1 ∧ costA cleared = 1 + 3 ∧
      Reach17 givenA oneTerm 2 ∧ costA oneTerm = 2 + 3 :=
  ⟨reach_cleared, by decide, reach_oneTerm, by decide⟩

/-! ## `a r b` after the names are on one term -/

/-- Along unobstructed sequences from a loop-free state whose two names are on one term,
`a r b` is never asserted. -/
theorem Reach17.arb_gone {s t : St} {n : Nat} (h : Reach17 s t n) (hs : LoopFree s)
    (hab : s.a = s.b) : (t.a, t.b) ∉ t.A := by
  have e : t.a = t.b := h.toReachAll.names_stay_merged hab
  rw [e]
  exact h.loopFree hs t.b

/-- After the obstructed identification in `givenA` the names are on one term and `a r b`
is asserted. The statement of `Reach17.arb_gone` is false with `ReachAll` in place of
`Reach17`: from `oneTerm`, adding `0 r 0` is one change. -/
theorem arb_not_gone :
    (givenA.identify 0 1).a = (givenA.identify 0 1).b ∧
      ((givenA.identify 0 1).a, (givenA.identify 0 1).b) ∈ (givenA.identify 0 1).A ∧
      ¬ ∀ (s t : St) (n : Nat), ReachAll s t n → LoopFree s → s.a = s.b → (t.a, t.b) ∉ t.A := by
  refine ⟨by decide, by decide, fun h => ?_⟩
  have st : Step17 oneTerm (oneTerm.addAssertion 0 0) :=
    Step17.addAssertion 0 0 (by decide) (by decide) (by decide)
  exact h oneTerm (oneTerm.addAssertion 0 0) 1 (ReachAll.step ReachAll.refl st) (by decide) rfl
    (by decide)

/-! ## Renaming the terms by an injective map -/

/-- A pair with both terms rewritten by `π`. -/
def renamePair (π : Nat → Nat) (p : Nat × Nat) : Nat × Nat := (π p.1, π p.2)

/-- The state with every term `x` written `π x`. -/
def rename (π : Nat → Nat) (s : St) : St :=
  ⟨s.T.map π, s.A.map (renamePair π), π s.a, π s.b⟩

theorem renamePair_injective {π : Nat → Nat} (hπ : Function.Injective π) :
    Function.Injective (renamePair π) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  exact Prod.ext (hπ (congrArg Prod.fst h)) (hπ (congrArg Prod.snd h))

theorem mem_rename_T {π : Nat → Nat} (hπ : Function.Injective π) {s : St} {x : Nat} :
    π x ∈ (rename π s).T ↔ x ∈ s.T := by
  show π x ∈ s.T.map π ↔ _
  rw [List.mem_map]
  exact ⟨fun ⟨y, hy, e⟩ => hπ e ▸ hy, fun h => ⟨x, h, rfl⟩⟩

theorem mem_rename_A {π : Nat → Nat} (hπ : Function.Injective π) {s : St} {x y : Nat} :
    (π x, π y) ∈ (rename π s).A ↔ (x, y) ∈ s.A := by
  show (π x, π y) ∈ s.A.map (renamePair π) ↔ _
  rw [List.mem_map]
  exact ⟨fun ⟨q, hq, e⟩ => renamePair_injective hπ (a₂ := (x, y)) e ▸ hq,
    fun h => ⟨(x, y), h, rfl⟩⟩

/-- Dropping one entry commutes with a one-to-one rewriting of the entries. -/
theorem filter_ne_map {α : Type} [DecidableEq α] {f : α → α} (hf : Function.Injective f)
    (l : List α) (p : α) :
    (l.filter (fun q => decide (q ≠ p))).map f = (l.map f).filter (fun q => decide (q ≠ f p)) := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro q _
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Function.comp]
  exact ⟨fun h e => h (hf e), fun h e => h (congrArg f e)⟩

theorem rename_remove {π : Nat → Nat} (hπ : Function.Injective π) (s : St) (p : Nat × Nat) :
    rename π (s.remove p) = (rename π s).remove (renamePair π p) :=
  congrArg (fun A => (⟨s.T.map π, A, π s.a, π s.b⟩ : St))
    (filter_ne_map (renamePair_injective hπ) s.A p)

theorem merge_rename {π : Nat → Nat} (hπ : Function.Injective π) (u v x : Nat) :
    π (merge u v x) = merge (π u) (π v) (π x) := by
  unfold merge
  by_cases h : x = v
  · rw [if_pos h, if_pos (congrArg π h)]
  · rw [if_neg h, if_neg (fun e => h (hπ e))]

theorem rename_identify {π : Nat → Nat} (hπ : Function.Injective π) (s : St) (u v : Nat) :
    rename π (s.identify u v) = (rename π s).identify (π u) (π v) := by
  have hT := filter_ne_map hπ s.T v
  have hA : (dedup (s.A.map (mergePair u v))).map (renamePair π) =
      dedup ((s.A.map (renamePair π)).map (mergePair (π u) (π v))) := by
    rw [← dedup_map (renamePair_injective hπ), List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro q _
    exact Prod.ext (merge_rename hπ u v q.1) (merge_rename hπ u v q.2)
  show (⟨(s.T.filter (fun x => decide (x ≠ v))).map π,
      (dedup (s.A.map (mergePair u v))).map (renamePair π),
      π (merge u v s.a), π (merge u v s.b)⟩ : St) =
    ⟨(s.T.map π).filter (fun x => decide (x ≠ π v)),
      dedup ((s.A.map (renamePair π)).map (mergePair (π u) (π v))),
      merge (π u) (π v) (π s.a), merge (π u) (π v) (π s.b)⟩
  rw [hT, hA, merge_rename hπ, merge_rename hπ]

/-- Renaming by an injective map commutes with each of the four changes. The two additions
commute for every map; removal and identification use injectivity
(`rename_needs_injective`). -/
theorem rename_commutes {π : Nat → Nat} (hπ : Function.Injective π) (s : St) :
    (∀ t, rename π (s.addTerm t) = (rename π s).addTerm (π t)) ∧
      (∀ x y, rename π (s.addAssertion x y) = (rename π s).addAssertion (π x) (π y)) ∧
      (∀ p, rename π (s.remove p) = (rename π s).remove (renamePair π p)) ∧
      (∀ u v, rename π (s.identify u v) = (rename π s).identify (π u) (π v)) :=
  ⟨fun _ => rfl, fun _ _ => rfl, rename_remove hπ s, rename_identify hπ s⟩

/-- A change read in the renamed state: the same kind of change, on the renamed terms. -/
def Step17.renamed {π : Nat → Nat} (hπ : Function.Injective π) {s t : St} :
    Step17 s t → Step17 (rename π s) (rename π t)
  | .addTerm x ht => Step17.addTerm (π x) (fun h => ht ((mem_rename_T hπ).1 h))
  | .addAssertion x y hx hy hnew =>
      Step17.addAssertion (π x) (π y) ((mem_rename_T hπ).2 hx) ((mem_rename_T hπ).2 hy)
        (fun h => hnew ((mem_rename_A hπ).1 h))
  | .remove p hp =>
      (rename_remove hπ s p).symm ▸
        Step17.remove (renamePair π p) ((mem_rename_A (x := p.1) (y := p.2) hπ).2 hp)
  | .identify u v hu hv huv =>
      (rename_identify hπ s u v).symm ▸
        Step17.identify (π u) (π v) ((mem_rename_T hπ).2 hu) ((mem_rename_T hπ).2 hv)
          (fun e => huv (hπ e))

/-- Rewriting the target state along an equation does not change the M1 status. -/
theorem obstructedM1_cast {s t t' : St} (e : t = t') (st : Step17 s t) :
    (e ▸ st : Step17 s t').ObstructedM1 ↔ st.ObstructedM1 := by
  subst e
  exact Iff.rfl

/-- The renamed change is M1-obstructed exactly when the change is. -/
theorem Step17.renamed_obstructedM1 {π : Nat → Nat} (hπ : Function.Injective π) {s t : St}
    (st : Step17 s t) : (st.renamed hπ).ObstructedM1 ↔ st.ObstructedM1 := by
  cases st with
  | addTerm x ht => exact Iff.rfl
  | addAssertion x y hx hy hnew =>
    exact ⟨fun (h : π x = π y) => hπ h, fun (h : x = y) => congrArg π h⟩
  | remove p hp => exact obstructedM1_cast _ _
  | identify u v hu hv huv =>
    refine (obstructedM1_cast _ _).trans ?_
    show ((π u, π v) ∈ (rename π s).A ∨ (π v, π u) ∈ (rename π s).A) ↔
      ((u, v) ∈ s.A ∨ (v, u) ∈ s.A)
    rw [mem_rename_A hπ, mem_rename_A hπ]

/-- The renamed state asserts some `x r x` exactly when the state does, so the M2 status of
a change is kept as well. -/
theorem hasXrx_rename {π : Nat → Nat} (hπ : Function.Injective π) (s : St) :
    HasXrx (rename π s) ↔ HasXrx s := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨⟨x, y⟩, hq, e⟩ := List.mem_map.1 hw
    have hxy : x = y := hπ ((congrArg Prod.fst e).trans (congrArg Prod.snd e).symm)
    exact ⟨y, hxy ▸ hq⟩
  · rintro ⟨x, hx⟩
    exact ⟨π x, (mem_rename_A hπ).2 hx⟩

/-- Renaming by an injective map carries loop-freeness, both ways. -/
theorem loopFree_rename {π : Nat → Nat} (hπ : Function.Injective π) (s : St) :
    LoopFree (rename π s) ↔ LoopFree s := by
  rw [loopFree_iff_not_hasXrx, loopFree_iff_not_hasXrx, hasXrx_rename hπ]

/-- An unobstructed sequence, renamed, is an unobstructed sequence of the same length. -/
theorem Reach17.rename {π : Nat → Nat} (hπ : Function.Injective π) {s t : St} {n : Nat}
    (h : Reach17 s t n) : Reach17 (rename π s) (rename π t) n := by
  induction h with
  | refl => exact Reach17.refl
  | step _ st hu ih =>
    exact Reach17.step ih (st.renamed hπ) (fun h => hu ((st.renamed_obstructedM1 hπ).1 h))

/-- A sequence, renamed, is a sequence of the same length. -/
theorem ReachAll.rename {π : Nat → Nat} (hπ : Function.Injective π) {s t : St} {n : Nat}
    (h : ReachAll s t n) : ReachAll (rename π s) (rename π t) n := by
  induction h with
  | refl => exact ReachAll.refl
  | step _ st ih => exact ReachAll.step ih (st.renamed hπ)

/-- Negative fixture: for the constant map `0`, which is not injective, `givenA` is
loop-free and its renaming asserts `0 r 0`; renaming does not commute with removing `0 r 1`
from `givenB`; and it does not commute with identifying `0` and `1` in `givenA`. -/
theorem rename_needs_injective :
    LoopFree givenA ∧ HasXrx (rename (fun _ => 0) givenA) ∧
      rename (fun _ => 0) (givenB.remove (0, 1)) ≠
        (rename (fun _ => 0) givenB).remove (renamePair (fun _ => 0) (0, 1)) ∧
      rename (fun _ => 0) (givenA.identify 0 1) ≠ (rename (fun _ => 0) givenA).identify 0 0 := by
  decide

/-- An injective instance: the successor map sends `givenA` to the listing on terms `1, 2`,
and the two-change sequence to `oneTerm` goes with it. -/
theorem rename_succ_fixture :
    Function.Injective Nat.succ ∧ rename Nat.succ givenA = ⟨[1, 2], [(1, 2)], 1, 2⟩ ∧
      Reach17 (rename Nat.succ givenA) (rename Nat.succ oneTerm) 2 :=
  ⟨fun _ _ h => Nat.succ.inj h, by decide, reach_oneTerm.rename (fun _ _ h => Nat.succ.inj h)⟩

/-! ## Two cost measures -/

/-- A change that puts the two names on one term while `a r b` is asserted between two
different terms leaves some `x r x` asserted. -/
theorem Step17.merged_names_has_xrx {s s' : St} (st : Step17 s s') (hne : s.a ≠ s.b)
    (hab : (s.a, s.b) ∈ s.A) (hm : s'.a = s'.b) : HasXrx s' := by
  cases st with
  | addTerm t ht => exact absurd hm hne
  | addAssertion x y hx hy hnew => exact absurd hm hne
  | remove p hp => exact absurd hm hne
  | identify u v hu hv huv => exact ⟨merge u v s.b, mem_identify.2 ⟨s.a, s.b, hm, rfl, hab⟩⟩

/-- Lower bound. Task: from `givenA`, reach a state whose two names are on one term and
which asserts no `x r x`. Comparison class: all sequences of changes, obstructed changes
included (`ReachAll`). Cost measure: the number of changes. Bound: at least two. -/
theorem merged_needs_two {t : St} {n : Nat} (h : ReachAll givenA t n) (hm : t.a = t.b)
    (hx : ¬ HasXrx t) : 2 ≤ n := by
  match n, h with
  | 0, h =>
    have e := h.zero_eq
    subst e
    exact absurd hm (by decide)
  | 1, h =>
    obtain ⟨st⟩ := h.one_step
    exact absurd (st.merged_names_has_xrx (by decide) (by decide) hm) hx
  | n + 2, _ => exact Nat.le_add_left 2 n

/-- `k` is the fewest changes from `givenA` to the listed state `t`. Task: reach `t` from
`givenA`. Comparison class: all sequences of changes, obstructed changes included
(`ReachAll`), for the lower bound; the bound is attained by a sequence of the smaller class
`Reach17`. Cost measure: the number of changes. -/
def FewestChanges (t : St) (k : Nat) : Prop :=
  Reach17 givenA t k ∧ ∀ n, ReachAll givenA t n → k ≤ n

/-- The fewest number of changes to a state is one number. -/
theorem fewest_unique {t : St} {k k' : Nat} (h : FewestChanges t k) (h' : FewestChanges t k') :
    k = k' :=
  Nat.le_antisymm (h.2 k' h'.1.toReachAll) (h'.2 k h.1.toReachAll)

/-- `cleared` is reached in one change and not in none. -/
theorem fewest_cleared : FewestChanges cleared 1 := by
  refine ⟨reach_cleared, fun n h => ?_⟩
  match n, h with
  | 0, h => exact absurd h.zero_eq (by decide)
  | n + 1, _ => exact Nat.le_add_left 1 n

/-- `oneTerm` is reached in two changes and not in fewer, even when obstructed changes may
be performed. -/
theorem fewest_oneTerm : FewestChanges oneTerm 2 :=
  ⟨reach_oneTerm, fun _ h => merged_needs_two h rfl (by decide)⟩

/-- `cleared` with its two terms listed in the other order. -/
def clearedRev : St := ⟨[1, 0], [], 0, 1⟩

/-- The fewest number of changes depends on the listing, not only on what is listed.
`clearedRev` lists the same terms, the same assertions and the same names as `cleared`,
which is one change from `givenA`; `clearedRev` is not one change from `givenA`, with or
without obstructed changes, so `1` is not its fewest number of changes. -/
theorem fewest_depends_on_listing :
    (∀ x ∈ clearedRev.T, x ∈ cleared.T) ∧ (∀ x ∈ cleared.T, x ∈ clearedRev.T) ∧
      clearedRev.A = cleared.A ∧ clearedRev.a = cleared.a ∧ clearedRev.b = cleared.b ∧
      FewestChanges cleared 1 ∧ ¬ ReachAll givenA clearedRev 1 ∧
      ¬ FewestChanges clearedRev 1 := by
  have hstep : ∀ s' : St, Step17 givenA s' → s' ≠ clearedRev := by
    intro s' st h
    cases st with
    | addTerm t ht =>
      have h3 : (3 : Nat) = 2 := congrArg (fun s : St => s.T.length) h
      exact absurd h3 (by decide)
    | addAssertion x y hx hy hnew =>
      have h2 : ([0, 1] : List Nat) = [1, 0] := congrArg St.T h
      exact absurd h2 (by decide)
    | remove p hp =>
      have h2 : ([0, 1] : List Nat) = [1, 0] := congrArg St.T h
      exact absurd h2 (by decide)
    | identify u v hu hv huv =>
      have h2 : ([0, 1] : List Nat).filter (fun x => decide (x ≠ v)) = [1, 0] :=
        congrArg St.T h
      have hv' : v ∈ ([0, 1] : List Nat) := hv
      have hlen : (([0, 1] : List Nat).filter (fun x => decide (x ≠ v))).length < 2 :=
        List.length_filter_lt_length_iff_exists.2
          ⟨v, hv', fun hd => (of_decide_eq_true hd) rfl⟩
      rw [h2] at hlen
      exact absurd hlen (by decide)
  have hone : ¬ ReachAll givenA clearedRev 1 := fun h =>
    match h.one_step with
    | ⟨st⟩ => hstep _ st rfl
  exact ⟨by decide, by decide, rfl, rfl, rfl, fewest_cleared, hone,
    fun h => hone h.1.toReachAll⟩

/-- The second cost measure, a chosen reading of "what is added": the signed difference
between the size of `s` and the size of `givenA`. It reads the endpoint only. -/
def addedCount (s : St) : Int := (s.size : Int) - (givenA.size : Int)

/-- Two cost measures on one task and one comparison class order two results oppositely.
By the number of changes `cleared` (1) comes before `oneTerm` (2); by `addedCount`
`oneTerm` (−2) comes before `cleared` (−1). -/
theorem additions_diverge :
    FewestChanges cleared 1 ∧ FewestChanges oneTerm 2 ∧
      addedCount cleared = -1 ∧ addedCount oneTerm = -2 ∧
      addedCount oneTerm < addedCount cleared :=
  ⟨fewest_cleared, fewest_oneTerm, by decide, by decide, by decide⟩

end WitnessedDifference.ObstructionReadings
