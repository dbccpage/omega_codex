import Aleph.«1.1.0.0.189.WdpBatch9»
import Aleph.«1.1.0.0.178.WdpBatch10»
import Aleph.«1.1.0.0.179.WdpBatch11»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/RungIso.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Regime isomorphism on `RungRegime`: well-formedness, counts and transport

Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b, research packages
* `research/second_class/lean/SecondClass/Count.lean` (`iso_data`, `iso_forms`, `insts_le`,
  `rules_le`, `reqs_le`, `length_le_of_nodup_sub`, `components_iso`, `size_iso`),
  `Counter.lean` (`insts_need_nodup`, `insts_need_wf`, `rules_need_nodup`, `rules_need_wf`,
  `reqs_need_nodup`, `reqs_need_wf`), `Clean.lean` (`nodup_insertNew`, `clean_step`,
  `clean_replay`, `genesis_clean`, `R2L_clean`, `R2F_clean`), `Rounds.lean`
  (`replayE_split`, here `replay_append`);
* `research/second_iso/lean/SecondIso/IsoKernel.lean` (`Iso`, `isoRefl`, `Iso.symm`,
  `Iso.cmap`, `Iso.wfCtx_cmap`, `Iso.derivable_imap`, `Iso.collapsed_transport`),
  `Transport.lean` (`separable_transport`, `demand_transport`, `hasDemand_iff_of_uniform`),
  `Trajectory.lean` (`first_demand_transport`, `first_demand_matched_of_uniform`,
  `replayE_renameSupply`, `first_demand_renameSupply`);
* `research/second_profile/lean/SecondProfile/Carry.lean` (`derivable_mapCtx`,
  `separable_iso`, `collapsed_iso`), `Classes.lean` (`holdsTwo_iso`);
* `research/second_response/lean/SecondResponse/Exhaust.lean`
  (`exhausted_iff_not_distinguishes`, `holdsTwo_iff_distinguishes`, `exhausted_of_rule`,
  `exhausted_of_no_inst`, `exhausted_of_le_one`, `exhausted_iso`).

Each of those packages restates one sealed kernel and one sealed isomorphism structure.
The archival copies of the sealed originals in this repository are
`atlas/finite_obstruction_calculus/genesis/lean4/Derivation/Minimality.lean` (`Iso`,
`isoRefl`), `IsoCollapse.lean` (`Iso.symm`, `collapsed_transport`) and `IsoCanon.lean`
(`Iso.trans`). This module is a Lean 4.33 core-only reconstruction on the carrier Omega
already has, `WdpBatch9.RungRegime` with `RungCtx`, `plugCtx`, `derivableRung`, `stepRung`,
`replayRung`, and it reuses `WdpBatch10.Stake`, `IsUniformStake`, `IsFirstDemandIndex`,
`first_demand_unique` and `WdpBatch11.sameComponentCounts`, `size_iso`.

## Provenance

Reconstructed on Omega's carrier, not bulk-copied; but parts follow the source closely.
Measured by exact match of comment-stripped lines against the source files listed above
and their kernels (`Kernel.lean`, `Inherited.lean`, `IndexSlice.lean` of `second_iso`),
408 of 1470 code lines (27.8 percent) coincide with a source line, and 164 of the 1028
lines of 25 or more characters (16.0 percent); with the three archival files counted as
well, 431 (29.3 percent) and 172 (16.7 percent). The longest run of consecutive coinciding
lines is 13, in `Iso.symm`. The counts include generic tactic lines.

* Close to the source, in statement and in derivation: the structure `Iso` (field for
  field, with the ranges restated), `Iso.refl`, `Iso.symm`, `Iso.trans`; the definitions
  `wf`, `wfCtx`, `slotOk`, `sortPair`, `honour`, `Dupfree`, `Clean`, `Related`, `Matched`,
  `renameSupply`; the nine fixture regimes of section 4 and `idIso`, which are those of
  `Counter.lean` up to the name of the carrier; the counting lemmas `nodup_map_of_inv`,
  `length_le_of_nodup_sub`, `count_le_of_inv`, `range_nodup`, `map_inv`, `insts_le`,
  `rules_le`, `reqs_le`, `sortPair_map` (`Count.lean`, `Carry.lean`); `wfCtx_cmap`,
  `derivable_imap` (`IsoKernel.lean`); `mem_insertNew`, `nodup_insertNew`,
  `getD_append_lt` (`Clean.lean`); `exhausted_iff_not_distinguishes`,
  `holdsTwo_iff_distinguishes`, `exhausted_of_no_inst` (`Exhaust.lean`);
  `replay_renameSupply` (`Trajectory.lean`).
* Restated or rearranged: the statements of the six countermodels, `separable_iso` and
  `collapsed_iso` as equivalences, `demand_transport`, the first-count statements, and
  the step theorems of section 7, which are split over `step_cases` and
  `replay_invariant`. The list under "Restated against the source" gives the differences.
* New here: the declarations listed under "Not in the source".

Layer: formal distinction. The module says which finite regimes a supplied relabelling
relates and which readings of a regime that relation keeps. It is not a structural
obstruction (no statement excludes a class of constructions), not an operational
specification (`stepRung` and `replayRung` are WdpBatch9's fixed functions, read here as
mathematical objects; no procedure is specified) and not a performed witnessing (no run of
any system is recorded).

## Content

1. `wf`, `wfCtx`, `separable`, `collapsed`, `separable_ne`. WdpBatch9 has neither
   well-formedness nor well-formed contexts; its `collapsedRung` quantifies over every
   context.
   `collapsed_iff_collapsedRung` states that on a well-formed regime the two readings of
   collapse agree; `collapsed_differs_off_wf` is a regime where they differ.
2. `Iso r s`: datum and form maps with explicit inverses on the admitted ranges, arity
   kept, instances, uniform rules and sorted requirements carried forward and backward as
   list membership. `Iso.refl` (sorted requirements), `Iso.symm`, `Iso.trans`,
   `iso_equivalence`. `MinimalSeparation.Iso4` has no rule fields; this structure has.
   `reqs_carried_unordered`: exchanging the two data of `baseR2L` is an isomorphism.
3. `iso_data`, `iso_forms` (no hypothesis on either regime). For `Clean` regimes (`wf` and
   no repeated instance, rule or requirement): `components_iso` gives
   `WdpBatch11.sameComponentCounts`, and `size_iso` feeds that into `WdpBatch11.size_iso`.
   The WdpBatch11 statement takes `sameComponentCounts` as its hypothesis; here it is
   derived from the isomorphism.
4. `insts_need_nodup`, `insts_need_wf`, `rules_need_nodup`, `rules_need_wf`,
   `reqs_need_nodup`, `reqs_need_wf`: for each list, two related regimes where only the
   named hypothesis fails and the source list is strictly longer. `bool_cleanness_lacks_wf`:
   `WdpBatch11.isCleanRegimeBool` holds on both regimes of such a pair.
5. `wfCtx_cmap`, `derivable_cmap`, `separable_iso`, `collapsed_iso`: no `wf` and no
   duplicate-freeness hypothesis; the only hypothesis is that the data are admitted in the
   source. `transport_needs_admitted` is a fixture where that hypothesis fails.
6. `demand_transport`, `hasDemand_iso_of_uniform`, `holdsTwo_iso`, `exhausted_iso` for the
   context reading, and `unarySeparated_iso`, `holdsTwoBool_iso`, `formExhaustedBool_iso`,
   `hasDemandBool_iso_of_uniform` for the Boolean unary reading of WdpBatch10 and
   WdpBatch11. `uniform_needed`: two isomorphic regimes and a non-uniform stake with a
   demand at one and none at the other, in both readings. `unarySeparated_separable` and
   `unary_reading_differs` relate the two readings.
7. `step_cases`, `wf_step`, `dupfree_step`, `reqs_sorted_step`, `clean_step`,
   `replay_invariant`, `wf_replay`, `clean_replay`, `base_regimes_clean`, `replay_append`;
   `no_return_to_class` feeds `components_iso` into
   `WdpBatch11.no_return_class_and_recurrence_is_stutter`.
8. `first_demand_matched_of_uniform`, `matched_first_counts_equal` (class-matched
   histories, uniform stake); `first_count_needs_uniform`: two class-matched histories
   whose first counts under a non-uniform stake are `6` and `5`. `replay_renameSupply`,
   `first_demand_renameSupply`, `firstDemandIndexOpt_renameSupply`.

## Admissions, by name

* `S0_lean_core_host`: Lean 4.33 core as host logic.
* `M2_indexed_context_family`: contexts `RungCtx` are an indexed family over a regime;
  `wfCtx` selects the ones a regime reads.
* `M3_step_history_dynamics`: `stepRung` and `replayRung` index regimes by event
  histories (sections 7 and 8 only).
* Chosen carrier: `RungRegime`, data and forms indexed by `Nat`, components as `List`.
* Chosen readout: `derivableRung` (instance membership or a uniform rule) at a plugged
  context; `separable` and `collapsed` read only well-formed contexts.
* The isomorphism datum is supplied: four maps `Nat → Nat` and the fifteen conditions of
  `Iso`. No theorem here constructs one from two regimes.
* `DecidableEq α` (explicit instance argument of `remove_one`, `length_le_of_nodup_sub`,
  `count_le_of_inv`, `mem_insertNew`, `nodup_insertNew`): deciding whether two list
  entries are equal.
* Declared stake: `WdpBatch10.Stake`, a label on every ordered pair of indices; `Uniform`
  is `∃ l, IsUniformStake S l`.

## Restated against the source

* The carrier is Omega's `RungRegime` kernel, not a per-package restatement of the sealed
  kernel. The step and replay functions agree with the sealed ones clause by clause.
* The range conditions of `Iso` read `d < r.data` and `f < r.forms.length`; the source
  writes `d ∈ List.range r.data`. Equivalent by `List.mem_range`.
* The six countermodels name their regimes, state the strict inequality that refutes the
  `≤` of the count theorem, and state which hypotheses still hold; the source states
  `∃ r s, … ∧ r.insts.length ≠ s.insts.length`.
* `collapsed_iso` is derived from `separable_iso` through `collapsed_iff_not_separable`
  (derivability is decidable); the source carries every context back.
* `Demand` has no separate "labelled" conjunct: a free label is honoured by every pair,
  so the conjunct follows (`demand_label_ne_free`). The stake is Omega's function type,
  without the source's `diag` field; a demand sits at `i < j`, so the diagonal is not read.
* `demand_transport` names the image pair, `sortPair (σ.dmap i, σ.dmap j)`; the source
  states `∃ i' j'`.
* First counts use `WdpBatch10.IsFirstDemandIndex` on `DemandAt`, which adds the bound
  `k ≤ n` on both sides; the source has its own `IsFirstDemand` without the bound.
* Constructive: every case split is on a decidable proposition through `Decidable.em`.
* Not in the source: `separable_ne`, `collapsed_iff_collapsedRung`,
  `collapsed_differs_off_wf`, `reqs_carried_unordered`, `refl_needs_sorted_reqs` (the
  source only remarks on it), `transport_needs_admitted`,
  `bool_cleanness_lacks_wf`, the Boolean-reading transports, `unarySeparated_separable`,
  `unary_reading_differs`, `step_cases`, `replay_invariant`, `reqs_sorted_step`,
  `no_return_to_class` in this form, `related_of_sorted`, `matched_refl` (both from
  ordered requirement pairs alone, not from `wf`), `matched_refl_needs_sorted_reqs`,
  `swap_histories_matched`, `swap_histories_first_count`, `first_count_needs_uniform`,
  `firstDemandIndexOpt_renameSupply`, `only_supply_tokens_inert`.

## Left out, OPEN, OWED

* Not carried: the step-keep theorems for exhaustion and distinguishing
  (`exhausted_step_keep`, `distinguishes_step_keep`, the four begin/end exhibits),
  `fresh_form_exhausted`, `no_exhausted_at_genesis`, `exhaustion_at_one`; the relabelling
  action and canonical-key soundness of `IsoCanon.lean`; `counts_not_of_class` (already in
  `WdpBatch11.rung6_succession_element_count_and_countermodels`).
* Not stated: that `Dupfree` and `WdpBatch11.isCleanRegimeBool` agree; the Boolean first
  index `firstDemandIndexOpt` along class-matched histories.
* OPEN in the source and here: whether a condition on the stake weaker than `Uniform`
  suffices for `hasDemand_iso_of_uniform`. `LabelPreserved` is sufficient for the forward
  direction along one isomorphism (`hasDemand_fwd`).
* No statement here concerns the transport replay of the WdpBatch9 stake menu; the E6 cell
  stays OPEN and nothing is claimed for E3 or E4.

## Negative fixtures

`collapsed_differs_off_wf`, `refl_needs_sorted_reqs`, the six `*_need_*` countermodels,
`bool_cleanness_lacks_wf`, `transport_needs_admitted`, `uniform_needed`,
`unary_reading_differs`, `matched_refl_needs_sorted_reqs`, `first_count_needs_uniform`,
`only_supply_tokens_inert`. `uniform_needed` is the fixture for `Uniform` at one pair of
regimes (`hasDemand_iso_of_uniform`); `first_count_needs_uniform` is the fixture for
`Uniform` along histories (`first_demand_matched_of_uniform`,
`matched_first_counts_equal`).
Positive witnesses, so that no hypothesis class is empty: `reqs_carried_unordered`,
`base_regimes_clean`, `swap_pair_clean` with `swapIso`, `uniform_inhabited`,
`demand_instances`, `swap_histories_matched`, `swap_histories_first_count`,
`exhaustion_instances`.

## Minima and bounds

The only least values stated are first counts. In `swap_histories_first_count` the task is
to reach a regime carrying a demand under `allApartStake`; the comparison class is the
prefixes of one history (`isoHistoryA`, then `isoHistoryB`) from `genesisRegime` of length
at most `5`; the cost measure is the prefix length, every event counted. The value is `2`.
In `first_count_needs_uniform` the task is to reach a regime carrying a demand under
`same12Stake`; the comparison class is the prefixes of one history (`lateHistoryA`, then
`lateHistoryB`) from `genesisRegime` of length at most `6`; the cost measure is the prefix
length. The values are `6` and `5`.
`insts_le`, `rules_le`, `reqs_le`, `data_le`, `forms_le` compare component counts of two
related regimes; they are not minima over any class.
-/

namespace WitnessedDifference.RungIso

open WitnessedDifference.WdpBatch9
open WitnessedDifference.WdpBatch10
open WitnessedDifference.WdpBatch11 (sameComponentCounts isCleanRegimeBool holdsTwoBool
  formDistinguishesBool formExhaustedBool)

/-! ## 1. Well-formed regimes and contexts -/

/-- Well-formed regime: every instance names an admitted form, has that form's arity and
names admitted data; every rule names an admitted form; every requirement is an ordered
pair of admitted data; every form has arity at least one. -/
def wf (r : RungRegime) : Prop :=
  (∀ p ∈ r.insts,
      p.1 < r.forms.length ∧ p.2.length = r.forms.getD p.1 0 ∧ ∀ a ∈ p.2, a < r.data) ∧
  (∀ f ∈ r.rules, f < r.forms.length) ∧
  (∀ q ∈ r.reqs, q.1 < q.2 ∧ q.2 < r.data) ∧
  (∀ a ∈ r.forms, 1 ≤ a)

instance (r : RungRegime) : Decidable (wf r) := by
  unfold wf; infer_instance

/-- A slot is admissible when it is a hole or names an admitted datum. -/
def slotOk (n : Nat) : Option Nat → Prop
  | none => True
  | some x => x < n

instance (n : Nat) (s : Option Nat) : Decidable (slotOk n s) :=
  match s with
  | none => isTrue trivial
  | some x => Nat.decLt x n

/-- Well-formed context of a regime: the form is admitted, the slot count is the form's
arity, at least one slot is a hole, every filled slot names an admitted datum. -/
def wfCtx (r : RungRegime) (c : RungCtx) : Prop :=
  c.form < r.forms.length ∧
  c.slots.length = r.forms.getD c.form 0 ∧
  none ∈ c.slots ∧
  ∀ s ∈ c.slots, slotOk r.data s

instance (r : RungRegime) (c : RungCtx) : Decidable (wfCtx r c) := by
  unfold wfCtx; infer_instance

/-- Some well-formed context reads the two data differently. -/
def separable (r : RungRegime) (d d' : Nat) : Prop :=
  ∃ c : RungCtx, wfCtx r c ∧
    ¬ (derivableRung r (plugCtx c d) ↔ derivableRung r (plugCtx c d'))

/-- Every well-formed context reads the two data alike. -/
def collapsed (r : RungRegime) (d d' : Nat) : Prop :=
  ∀ c : RungCtx, wfCtx r c →
    (derivableRung r (plugCtx c d) ↔ derivableRung r (plugCtx c d'))

/-- Collapse is the negation of separability. Derivability is decidable, so no
double-negation step is taken on an undecidable proposition. -/
theorem collapsed_iff_not_separable (r : RungRegime) (d d' : Nat) :
    collapsed r d d' ↔ ¬ separable r d d' := by
  constructor
  · intro h ⟨c, hc, hne⟩
    exact hne (h c hc)
  · intro h c hc
    cases Decidable.em (derivableRung r (plugCtx c d) ↔ derivableRung r (plugCtx c d')) with
    | inl hd => exact hd
    | inr hd => exact absurd ⟨c, hc, hd⟩ h

/-- Separable data are different: no context reads a datum differently from itself. -/
theorem separable_ne {r : RungRegime} {d d' : Nat} (h : separable r d d') : d ≠ d' := by
  intro e
  obtain ⟨c, _, hne⟩ := h
  rw [e] at hne
  exact hne Iff.rfl

/-- Every argument of an admitted datum plugged into a well-formed context is admitted. -/
theorem plug_args_lt {r : RungRegime} {c : RungCtx} (hc : wfCtx r c) {d : Nat}
    (hd : d < r.data) : ∀ a ∈ (plugCtx c d).2, a < r.data := by
  intro a ha
  obtain ⟨sl, hsl, hsa⟩ := List.mem_map.mp ha
  cases sl with
  | none => rw [← hsa]; exact hd
  | some x => rw [← hsa]; exact hc.2.2.2 (some x) hsl

/-- A context without a hole plugs to the same instance whatever the datum. -/
theorem plug_eq_of_no_hole {c : RungCtx} (h : none ∉ c.slots) (d d' : Nat) :
    plugCtx c d = plugCtx c d' := by
  have hm : c.slots.map (fun s => s.getD d) = c.slots.map (fun s => s.getD d') := by
    apply List.map_congr_left
    intro sl hsl
    cases sl with
    | none => exact absurd hsl h
    | some x => rfl
  show (c.form, c.slots.map (fun s => s.getD d)) = (c.form, c.slots.map (fun s => s.getD d'))
  rw [hm]

/-- In a well-formed regime, a context with a hole whose plugging is an admitted instance
is a well-formed context. -/
theorem wfCtx_of_plug_mem {r : RungRegime} (hwf : wf r) {c : RungCtx} (hole : none ∈ c.slots)
    {d : Nat} (hm : plugCtx c d ∈ r.insts) : wfCtx r c := by
  obtain ⟨h1, h2, h3⟩ := hwf.1 (plugCtx c d) hm
  refine ⟨h1, ?_, hole, ?_⟩
  · have hl : (plugCtx c d).2.length = c.slots.length := List.length_map _
    rw [← hl]; exact h2
  · intro sl hsl
    cases sl with
    | none => trivial
    | some x => exact h3 x (List.mem_map.mpr ⟨some x, hsl, rfl⟩)

/-- On a well-formed regime, collapse over well-formed contexts and WdpBatch9's
`collapsedRung` over all contexts are the same relation. -/
theorem collapsed_iff_collapsedRung {r : RungRegime} (hwf : wf r) (d d' : Nat) :
    collapsed r d d' ↔ collapsedRung r d d' := by
  constructor
  · intro h c
    cases Decidable.em (wfCtx r c) with
    | inl hc => exact h c hc
    | inr hc =>
      cases Decidable.em (none ∈ c.slots) with
      | inr hole => rw [plug_eq_of_no_hole hole d d']
      | inl hole =>
        have key : ∀ x, derivableRung r (plugCtx c x) ↔ c.form ∈ r.rules := by
          intro x
          constructor
          · intro hx
            cases hx with
            | inl hx => exact absurd (wfCtx_of_plug_mem hwf hole hx) hc
            | inr hx => exact hx
          · intro hx; exact Or.inr hx
        exact (key d).trans (key d').symm
  · intro h c _
    exact h c

/-- An instance on a form that was never admitted. -/
def strayInstance : RungRegime := ⟨2, [], [(0, [0])], [], []⟩

/-- Negative fixture for `collapsed_iff_collapsedRung`: `strayInstance` is not well formed,
its two data are collapsed over well-formed contexts (it has none), and `collapsedRung`
fails at the context `⟨0, [none]⟩`. -/
theorem collapsed_differs_off_wf :
    ¬ wf strayInstance ∧ collapsed strayInstance 0 1 ∧ ¬ collapsedRung strayInstance 0 1 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro c hc
    exact absurd hc.1 (Nat.not_lt_zero _)
  · intro h
    exact absurd (h ⟨0, [none]⟩) (by decide)

/-! ## 2. The regime isomorphism -/

/-- A requirement pair put in order. -/
def sortPair (p : Nat × Nat) : Nat × Nat :=
  if p.1 ≤ p.2 then p else (p.2, p.1)

/-- The first entry of a sorted pair is at most the second. -/
theorem sortPair_sorted (p : Nat × Nat) : (sortPair p).1 ≤ (sortPair p).2 := by
  unfold sortPair
  cases Decidable.em (p.1 ≤ p.2) with
  | inl h => rw [if_pos h]; exact h
  | inr h => rw [if_neg h]; exact Nat.le_of_lt (Nat.lt_of_not_le h)

/-- Sorting, mapping both entries and sorting again is mapping and sorting. -/
theorem sortPair_map (g : Nat → Nat) (p : Nat × Nat) :
    sortPair (g (sortPair p).1, g (sortPair p).2) = sortPair (g p.1, g p.2) := by
  cases Decidable.em (p.1 ≤ p.2) with
  | inl h =>
    have hs : sortPair p = p := if_pos h
    rw [hs]
  | inr h =>
    have hs : sortPair p = (p.2, p.1) := if_neg h
    rw [hs]
    show (if g p.2 ≤ g p.1 then (g p.2, g p.1) else (g p.1, g p.2)) =
      (if g p.1 ≤ g p.2 then (g p.1, g p.2) else (g p.2, g p.1))
    cases Decidable.em (g p.2 ≤ g p.1) with
    | inl h1 =>
      cases Decidable.em (g p.1 ≤ g p.2) with
      | inl h2 => rw [if_pos h1, if_pos h2, Nat.le_antisymm h1 h2]
      | inr h2 => rw [if_pos h1, if_neg h2]
    | inr h1 =>
      have h2 : g p.1 ≤ g p.2 := Nat.le_of_lt (Nat.lt_of_not_le h1)
      rw [if_neg h1, if_pos h2]

/-- Isomorphism of regimes. `dmap`/`dinv` and `fmap`/`finv` are two-sided inverses on the
admitted ranges of data and forms; arities are kept; instances, uniform rules and sorted
requirements are carried forward and backward as list membership. Membership does not see
a repeated entry, and the maps are unconstrained outside the admitted ranges. -/
structure Iso (r s : RungRegime) where
  dmap : Nat → Nat
  dinv : Nat → Nat
  fmap : Nat → Nat
  finv : Nat → Nat
  dmap_lt : ∀ d, d < r.data → dmap d < s.data
  dinv_lt : ∀ d, d < s.data → dinv d < r.data
  dinv_dmap : ∀ d, d < r.data → dinv (dmap d) = d
  dmap_dinv : ∀ d, d < s.data → dmap (dinv d) = d
  fmap_lt : ∀ f, f < r.forms.length → fmap f < s.forms.length
  finv_lt : ∀ f, f < s.forms.length → finv f < r.forms.length
  finv_fmap : ∀ f, f < r.forms.length → finv (fmap f) = f
  fmap_finv : ∀ f, f < s.forms.length → fmap (finv f) = f
  arity : ∀ f, f < r.forms.length → s.forms.getD (fmap f) 0 = r.forms.getD f 0
  insts_fwd : ∀ p ∈ r.insts, (fmap p.1, p.2.map dmap) ∈ s.insts
  insts_bwd : ∀ p ∈ s.insts, (finv p.1, p.2.map dinv) ∈ r.insts
  rules_fwd : ∀ f ∈ r.rules, fmap f ∈ s.rules
  rules_bwd : ∀ f ∈ s.rules, finv f ∈ r.rules
  reqs_fwd : ∀ q ∈ r.reqs, sortPair (dmap q.1, dmap q.2) ∈ s.reqs
  reqs_bwd : ∀ q ∈ s.reqs, sortPair (dinv q.1, dinv q.2) ∈ r.reqs

/-- Requirement pairs are carried as unordered pairs: exchanging the two data of
`WdpBatch9.baseR2L`, whose one requirement is `(0, 1)`, is an isomorphism of that regime
with itself, because the image `(1, 0)` is put in order before it is looked up. -/
theorem reqs_carried_unordered :
    ∃ σ : Iso baseR2L baseR2L, σ.dmap 0 = 1 ∧ σ.dmap 1 = 0 :=
  ⟨⟨fun d => 1 - d, fun d => 1 - d, id, id, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩, rfl, rfl⟩

/-- The identity isomorphism of a regime whose requirement pairs are in order. -/
def Iso.refl (r : RungRegime) (hreqs : ∀ q ∈ r.reqs, q.1 ≤ q.2) : Iso r r where
  dmap := id
  dinv := id
  fmap := id
  finv := id
  dmap_lt := fun _ hd => hd
  dinv_lt := fun _ hd => hd
  dinv_dmap := fun _ _ => rfl
  dmap_dinv := fun _ _ => rfl
  fmap_lt := fun _ hf => hf
  finv_lt := fun _ hf => hf
  finv_fmap := fun _ _ => rfl
  fmap_finv := fun _ _ => rfl
  arity := fun _ _ => rfl
  insts_fwd := fun p hp => by
    show (p.1, p.2.map id) ∈ r.insts
    rw [List.map_id]; exact hp
  insts_bwd := fun p hp => by
    show (p.1, p.2.map id) ∈ r.insts
    rw [List.map_id]; exact hp
  rules_fwd := fun _ hf => hf
  rules_bwd := fun _ hf => hf
  reqs_fwd := fun q hq => by
    have e : sortPair (id q.1, id q.2) = q := if_pos (hreqs q hq)
    rw [e]; exact hq
  reqs_bwd := fun q hq => by
    have e : sortPair (id q.1, id q.2) = q := if_pos (hreqs q hq)
    rw [e]; exact hq

/-- The inverse isomorphism: the maps and the forward and backward conditions exchanged.
Only `arity` needs a computation. -/
def Iso.symm {r s : RungRegime} (σ : Iso r s) : Iso s r where
  dmap := σ.dinv
  dinv := σ.dmap
  fmap := σ.finv
  finv := σ.fmap
  dmap_lt := σ.dinv_lt
  dinv_lt := σ.dmap_lt
  dinv_dmap := σ.dmap_dinv
  dmap_dinv := σ.dinv_dmap
  fmap_lt := σ.finv_lt
  finv_lt := σ.fmap_lt
  finv_fmap := σ.fmap_finv
  fmap_finv := σ.finv_fmap
  arity := fun f hf => by
    have h := σ.arity (σ.finv f) (σ.finv_lt f hf)
    rw [σ.fmap_finv f hf] at h
    exact h.symm
  insts_fwd := σ.insts_bwd
  insts_bwd := σ.insts_fwd
  rules_fwd := σ.rules_bwd
  rules_bwd := σ.rules_fwd
  reqs_fwd := σ.reqs_bwd
  reqs_bwd := σ.reqs_fwd

/-- The composite isomorphism. The requirement fields use `sortPair_map`. -/
def Iso.trans {r s t : RungRegime} (σ : Iso r s) (τ : Iso s t) : Iso r t where
  dmap := fun d => τ.dmap (σ.dmap d)
  dinv := fun d => σ.dinv (τ.dinv d)
  fmap := fun f => τ.fmap (σ.fmap f)
  finv := fun f => σ.finv (τ.finv f)
  dmap_lt := fun d hd => τ.dmap_lt _ (σ.dmap_lt d hd)
  dinv_lt := fun d hd => σ.dinv_lt _ (τ.dinv_lt d hd)
  dinv_dmap := fun d hd => by
    show σ.dinv (τ.dinv (τ.dmap (σ.dmap d))) = d
    rw [τ.dinv_dmap _ (σ.dmap_lt d hd), σ.dinv_dmap d hd]
  dmap_dinv := fun d hd => by
    show τ.dmap (σ.dmap (σ.dinv (τ.dinv d))) = d
    rw [σ.dmap_dinv _ (τ.dinv_lt d hd), τ.dmap_dinv d hd]
  fmap_lt := fun f hf => τ.fmap_lt _ (σ.fmap_lt f hf)
  finv_lt := fun f hf => σ.finv_lt _ (τ.finv_lt f hf)
  finv_fmap := fun f hf => by
    show σ.finv (τ.finv (τ.fmap (σ.fmap f))) = f
    rw [τ.finv_fmap _ (σ.fmap_lt f hf), σ.finv_fmap f hf]
  fmap_finv := fun f hf => by
    show τ.fmap (σ.fmap (σ.finv (τ.finv f))) = f
    rw [σ.fmap_finv _ (τ.finv_lt f hf), τ.fmap_finv f hf]
  arity := fun f hf => by
    show t.forms.getD (τ.fmap (σ.fmap f)) 0 = r.forms.getD f 0
    rw [τ.arity _ (σ.fmap_lt f hf), σ.arity f hf]
  insts_fwd := fun p hp => by
    have h2 := τ.insts_fwd _ (σ.insts_fwd p hp)
    rw [List.map_map] at h2
    exact h2
  insts_bwd := fun p hp => by
    have h2 := σ.insts_bwd _ (τ.insts_bwd p hp)
    rw [List.map_map] at h2
    exact h2
  rules_fwd := fun f hf => τ.rules_fwd _ (σ.rules_fwd f hf)
  rules_bwd := fun f hf => σ.rules_bwd _ (τ.rules_bwd f hf)
  reqs_fwd := fun q hq => by
    have h2 := τ.reqs_fwd _ (σ.reqs_fwd q hq)
    rw [sortPair_map τ.dmap (σ.dmap q.1, σ.dmap q.2)] at h2
    exact h2
  reqs_bwd := fun q hq => by
    have h2 := σ.reqs_bwd _ (τ.reqs_bwd q hq)
    rw [sortPair_map σ.dinv (τ.dinv q.1, τ.dinv q.2)] at h2
    exact h2

/-- A well-formed regime has its requirement pairs in order. -/
theorem wf_reqs_sorted {r : RungRegime} (hwf : wf r) : ∀ q ∈ r.reqs, q.1 ≤ q.2 :=
  fun q hq => Nat.le_of_lt (hwf.2.2.1 q hq).1

/-- Being related by some `Iso` is reflexive on regimes with ordered requirement pairs (so
on every well-formed regime, by `wf_reqs_sorted`), symmetric and transitive. -/
theorem iso_equivalence :
    (∀ r : RungRegime, (∀ q ∈ r.reqs, q.1 ≤ q.2) → Nonempty (Iso r r)) ∧
    (∀ r s : RungRegime, Nonempty (Iso r s) → Nonempty (Iso s r)) ∧
    (∀ r s t : RungRegime, Nonempty (Iso r s) → Nonempty (Iso s t) → Nonempty (Iso r t)) :=
  ⟨fun r hreqs => ⟨Iso.refl r hreqs⟩,
   fun _ _ ⟨σ⟩ => ⟨σ.symm⟩,
   fun _ _ _ ⟨σ⟩ ⟨τ⟩ => ⟨σ.trans τ⟩⟩

/-- One requirement, written in the wrong order. -/
def reversedReq : RungRegime := ⟨2, [], [], [], [(1, 0)]⟩

/-- Negative fixture for reflexivity: `reversedReq` is related to itself by no `Iso`,
because the image of its requirement is sorted and its only requirement is not. -/
theorem refl_needs_sorted_reqs : ¬ Nonempty (Iso reversedReq reversedReq) := by
  intro ⟨σ⟩
  have h := σ.reqs_fwd (1, 0) (List.mem_singleton.mpr rfl)
  have hs := sortPair_sorted (σ.dmap 1, σ.dmap 0)
  have he : sortPair (σ.dmap 1, σ.dmap 0) = (1, 0) := List.mem_singleton.mp h
  rw [he] at hs
  exact absurd hs (by decide)

/-- The datum map is injective on the admitted data. -/
theorem dmap_inj {r s : RungRegime} (σ : Iso r s) {a b : Nat}
    (ha : a < r.data) (hb : b < r.data) (h : σ.dmap a = σ.dmap b) : a = b := by
  rw [← σ.dinv_dmap a ha, ← σ.dinv_dmap b hb, h]

/-- The form map is injective on the admitted forms. -/
theorem fmap_inj {r s : RungRegime} (σ : Iso r s) {a b : Nat}
    (ha : a < r.forms.length) (hb : b < r.forms.length) (h : σ.fmap a = σ.fmap b) : a = b := by
  rw [← σ.finv_fmap a ha, ← σ.finv_fmap b hb, h]

/-! ## 3. Component counts across the isomorphism -/

/-- A map with a left inverse on a list keeps it free of repeated entries. -/
theorem nodup_map_of_inv {α β : Type} (f : α → β) (g : β → α) :
    ∀ l : List α, (∀ x ∈ l, g (f x) = x) → l.Nodup → (l.map f).Nodup := by
  intro l
  induction l with
  | nil => intro _ _; exact List.Pairwise.nil
  | cons a t ih =>
    intro hinv hnd
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun x hx => hinv x (List.mem_cons_of_mem _ hx)) hnd.2⟩
    intro hmem
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
    have h1 : g (f y) = y := hinv y (List.mem_cons_of_mem _ hy)
    have h2 : g (f a) = a := hinv a (List.mem_cons_self)
    rw [hfy] at h1
    have hya : y = a := h1.symm.trans h2
    exact hnd.1 (hya ▸ hy)

/-- One occurrence of a member can be removed from a list: the result is one shorter and
keeps every other entry. -/
theorem remove_one {α : Type} [DecidableEq α] (a : α) :
    ∀ l : List α, a ∈ l →
      ∃ l' : List α, l'.length + 1 = l.length ∧ ∀ x ∈ l, x ≠ a → x ∈ l' := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons y ys ih =>
    intro h
    cases Decidable.em (y = a) with
    | inl hy =>
      refine ⟨ys, rfl, fun x hx hxa => ?_⟩
      cases List.mem_cons.mp hx with
      | inl hxy => exact absurd (hxy.trans hy) hxa
      | inr hx => exact hx
    | inr hy =>
      have hys : a ∈ ys := by
        cases List.mem_cons.mp h with
        | inl hay => exact absurd hay.symm hy
        | inr h => exact h
      obtain ⟨l', hl, hmem⟩ := ih hys
      refine ⟨y :: l', ?_, fun x hx hxa => ?_⟩
      · show l'.length + 1 + 1 = ys.length + 1
        rw [hl]
      · cases List.mem_cons.mp hx with
        | inl hxy => exact List.mem_cons.mpr (Or.inl hxy)
        | inr hx => exact List.mem_cons.mpr (Or.inr (hmem x hx hxa))

/-- A list without a repeated entry, every entry of which lies in a second list, is no
longer than the second list. -/
theorem length_le_of_nodup_sub {α : Type} [DecidableEq α] :
    ∀ l₁ l₂ : List α, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ _ _; exact Nat.zero_le _
  | cons a t ih =>
    intro l₂ hnd hsub
    rw [List.nodup_cons] at hnd
    obtain ⟨l', hl, hmem⟩ := remove_one a l₂ (hsub a (List.mem_cons_self))
    have ht : ∀ x ∈ t, x ∈ l' := by
      intro x hx
      have hxa : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact hmem x (hsub x (List.mem_cons_of_mem _ hx)) hxa
    have h1 := ih l' hnd.2 ht
    show t.length + 1 ≤ l₂.length
    omega

/-- A list without a repeated entry, carried into a second list by a map with a left
inverse on it, is no longer than the second list. -/
theorem count_le_of_inv {α : Type} [DecidableEq α] (f g : α → α)
    (l₁ l₂ : List α) (hnd : l₁.Nodup) (hinv : ∀ x ∈ l₁, g (f x) = x)
    (hmap : ∀ x ∈ l₁, f x ∈ l₂) : l₁.length ≤ l₂.length := by
  have h := length_le_of_nodup_sub (l₁.map f) l₂ (nodup_map_of_inv f g l₁ hinv hnd)
    (fun y hy => by
      obtain ⟨x, hx, hxy⟩ := List.mem_map.mp hy
      rw [← hxy]
      exact hmap x hx)
  rw [List.length_map] at h
  exact h

/-- The list `0, …, n - 1` holds no index twice. -/
theorem range_nodup (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ k ih =>
    rw [List.range_succ, List.nodup_append]
    refine ⟨ih, List.pairwise_singleton _ k, ?_⟩
    intro x hx y hy hxy
    rw [List.mem_singleton] at hy
    have hlt : x < k := List.mem_range.mp hx
    omega

/-- An isomorphism does not lower the number of data. -/
theorem data_le {r s : RungRegime} (σ : Iso r s) : r.data ≤ s.data := by
  have h := count_le_of_inv σ.dmap σ.dinv (List.range r.data) (List.range s.data)
    (range_nodup r.data)
    (fun d hd => σ.dinv_dmap d (List.mem_range.mp hd))
    (fun d hd => List.mem_range.mpr (σ.dmap_lt d (List.mem_range.mp hd)))
  rw [List.length_range, List.length_range] at h
  exact h

/-- An isomorphism does not lower the number of forms. -/
theorem forms_le {r s : RungRegime} (σ : Iso r s) : r.forms.length ≤ s.forms.length := by
  have h := count_le_of_inv σ.fmap σ.finv (List.range r.forms.length)
    (List.range s.forms.length) (range_nodup r.forms.length)
    (fun f hf => σ.finv_fmap f (List.mem_range.mp hf))
    (fun f hf => List.mem_range.mpr (σ.fmap_lt f (List.mem_range.mp hf)))
  rw [List.length_range, List.length_range] at h
  exact h

/-- Related regimes have the same number of data. No hypothesis on either regime. -/
theorem iso_data {r s : RungRegime} (σ : Iso r s) : r.data = s.data :=
  Nat.le_antisymm (data_le σ) (data_le σ.symm)

/-- Related regimes have the same number of forms. No hypothesis on either regime. -/
theorem iso_forms {r s : RungRegime} (σ : Iso r s) : r.forms.length = s.forms.length :=
  Nat.le_antisymm (forms_le σ) (forms_le σ.symm)

/-- A map followed by a left inverse on a list returns the list. -/
theorem map_inv (f g : Nat → Nat) :
    ∀ l : List Nat, (∀ a ∈ l, g (f a) = a) → (l.map f).map g = l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a t ih =>
    intro h
    show g (f a) :: (t.map f).map g = a :: t
    rw [h a (List.mem_cons_self), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- A well-formed source with no repeated instance has at most as many instances as any
regime it is related to. Nothing is assumed of the target. Of `wf r` only the instance
clause is read (admitted form, admitted arguments). -/
theorem insts_le {r s : RungRegime} (hwf : wf r) (hnd : r.insts.Nodup) (σ : Iso r s) :
    r.insts.length ≤ s.insts.length :=
  count_le_of_inv (fun p => (σ.fmap p.1, p.2.map σ.dmap))
    (fun p => (σ.finv p.1, p.2.map σ.dinv)) r.insts s.insts hnd
    (fun p hp => by
      show (σ.finv (σ.fmap p.1), (p.2.map σ.dmap).map σ.dinv) = p
      rw [σ.finv_fmap p.1 (hwf.1 p hp).1,
        map_inv σ.dmap σ.dinv p.2 (fun a ha => σ.dinv_dmap a ((hwf.1 p hp).2.2 a ha))])
    σ.insts_fwd

/-- A well-formed source with no repeated rule has at most as many rules as any regime it
is related to. Of `wf r` only the rule clause is read. -/
theorem rules_le {r s : RungRegime} (hwf : wf r) (hnd : r.rules.Nodup) (σ : Iso r s) :
    r.rules.length ≤ s.rules.length :=
  count_le_of_inv σ.fmap σ.finv r.rules s.rules hnd
    (fun f hf => σ.finv_fmap f (hwf.2.1 f hf)) σ.rules_fwd

/-- A well-formed source with no repeated requirement has at most as many requirements as
any regime it is related to. Of `wf r` only the requirement clause is read. -/
theorem reqs_le {r s : RungRegime} (hwf : wf r) (hnd : r.reqs.Nodup) (σ : Iso r s) :
    r.reqs.length ≤ s.reqs.length :=
  count_le_of_inv (fun q => sortPair (σ.dmap q.1, σ.dmap q.2))
    (fun q => sortPair (σ.dinv q.1, σ.dinv q.2)) r.reqs s.reqs hnd
    (fun q hq => by
      show sortPair (σ.dinv (sortPair (σ.dmap q.1, σ.dmap q.2)).1,
          σ.dinv (sortPair (σ.dmap q.1, σ.dmap q.2)).2) = q
      rw [sortPair_map σ.dinv (σ.dmap q.1, σ.dmap q.2)]
      have h1 := (hwf.2.2.1 q hq).1
      have h2 := (hwf.2.2.1 q hq).2
      show sortPair (σ.dinv (σ.dmap q.1), σ.dinv (σ.dmap q.2)) = q
      rw [σ.dinv_dmap q.1 (Nat.lt_trans h1 h2), σ.dinv_dmap q.2 h2]
      exact if_pos (Nat.le_of_lt h1))
    σ.reqs_fwd

/-- No instance, rule or requirement is listed twice. -/
def Dupfree (r : RungRegime) : Prop :=
  r.insts.Nodup ∧ r.rules.Nodup ∧ r.reqs.Nodup

instance (r : RungRegime) : Decidable (Dupfree r) := by
  unfold Dupfree; infer_instance

/-- Well formed, and no instance, rule or requirement listed twice. -/
def Clean (r : RungRegime) : Prop :=
  wf r ∧ Dupfree r

instance (r : RungRegime) : Decidable (Clean r) := by
  unfold Clean; infer_instance

/-- Two clean regimes related by an `Iso` have all five component counts equal. The
conclusion is WdpBatch11's `sameComponentCounts`, here derived from the isomorphism. -/
theorem components_iso {r s : RungRegime} (hr : Clean r) (hs : Clean s) (σ : Iso r s) :
    sameComponentCounts r s :=
  ⟨iso_data σ, iso_forms σ,
    Nat.le_antisymm (insts_le hr.1 hr.2.1 σ) (insts_le hs.1 hs.2.1 σ.symm),
    Nat.le_antisymm (rules_le hr.1 hr.2.2.1 σ) (rules_le hs.1 hs.2.2.1 σ.symm),
    Nat.le_antisymm (reqs_le hr.1 hr.2.2.2 σ) (reqs_le hs.1 hs.2.2.2 σ.symm)⟩

/-- Two clean regimes related by an `Iso` have one element count: `components_iso`
discharges the hypothesis of `WdpBatch11.size_iso`. -/
theorem size_iso {r s : RungRegime} (hr : Clean r) (hs : Clean s) (σ : Iso r s) :
    rungElems r = rungElems s :=
  WitnessedDifference.WdpBatch11.size_iso (components_iso hr hs σ)

/-! ## 4. Neither hypothesis of the count theorems can be dropped -/

/-- One instance listed twice. -/
def instTwice : RungRegime := ⟨1, [1], [(0, [0]), (0, [0])], [], []⟩
/-- The same instance listed once. -/
def instOnce : RungRegime := ⟨1, [1], [(0, [0])], [], []⟩
/-- A second instance naming the datum index `5`, outside the admitted range. -/
def instOutside : RungRegime := ⟨1, [1], [(0, [0]), (0, [5])], [], []⟩

/-- One uniform rule listed twice. -/
def ruleTwice : RungRegime := ⟨0, [1], [], [0, 0], []⟩
/-- The same rule listed once. -/
def ruleOnce : RungRegime := ⟨0, [1], [], [0], []⟩
/-- A second rule naming the form index `5`, outside the admitted range. -/
def ruleOutside : RungRegime := ⟨0, [1], [], [0, 5], []⟩

/-- One requirement listed twice. -/
def reqTwice : RungRegime := ⟨2, [], [], [], [(0, 1), (0, 1)]⟩
/-- The same requirement listed once. -/
def reqOnce : RungRegime := ⟨2, [], [], [], [(0, 1)]⟩
/-- The requirement listed in both orders. -/
def reqReversed : RungRegime := ⟨2, [], [], [], [(0, 1), (1, 0)]⟩

/-- An isomorphism all of whose maps are the identity, from its eleven remaining
conditions. -/
def idIso (r s : RungRegime)
    (dmap_lt : ∀ d, d < r.data → d < s.data)
    (dinv_lt : ∀ d, d < s.data → d < r.data)
    (fmap_lt : ∀ f, f < r.forms.length → f < s.forms.length)
    (finv_lt : ∀ f, f < s.forms.length → f < r.forms.length)
    (arity : ∀ f, f < r.forms.length → s.forms.getD f 0 = r.forms.getD f 0)
    (insts_fwd : ∀ p ∈ r.insts, (p.1, p.2.map id) ∈ s.insts)
    (insts_bwd : ∀ p ∈ s.insts, (p.1, p.2.map id) ∈ r.insts)
    (rules_fwd : ∀ f ∈ r.rules, f ∈ s.rules)
    (rules_bwd : ∀ f ∈ s.rules, f ∈ r.rules)
    (reqs_fwd : ∀ q ∈ r.reqs, sortPair (q.1, q.2) ∈ s.reqs)
    (reqs_bwd : ∀ q ∈ s.reqs, sortPair (q.1, q.2) ∈ r.reqs) :
    Iso r s :=
  ⟨id, id, id, id, dmap_lt, dinv_lt, fun _ _ => rfl, fun _ _ => rfl,
    fmap_lt, finv_lt, fun _ _ => rfl, fun _ _ => rfl, arity,
    insts_fwd, insts_bwd, rules_fwd, rules_bwd, reqs_fwd, reqs_bwd⟩

/-- `instTwice` to `instOnce` by identity maps. -/
def instTwiceIso : Iso instTwice instOnce :=
  idIso _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `instOutside` to `instOnce`: the datum map sends every index to `0`, so the instance
naming index `5` lands on the instance the target already has. -/
def instOutsideIso : Iso instOutside instOnce :=
  ⟨fun _ => 0, id, id, id, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

/-- `ruleTwice` to `ruleOnce` by identity maps. -/
def ruleTwiceIso : Iso ruleTwice ruleOnce :=
  idIso _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `ruleOutside` to `ruleOnce`: the form map sends every index to `0`. -/
def ruleOutsideIso : Iso ruleOutside ruleOnce :=
  ⟨id, id, fun _ => 0, id, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

/-- `reqTwice` to `reqOnce` by identity maps. -/
def reqTwiceIso : Iso reqTwice reqOnce :=
  idIso _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `reqReversed` to `reqOnce` by identity maps: sorting carries `(1, 0)` onto `(0, 1)`. -/
def reqReversedIso : Iso reqReversed reqOnce :=
  idIso _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `insts_le` needs its duplicate-freeness hypothesis: `instTwice` is well formed with
duplicate-free rules and requirements, `instOnce` is clean, the two are related, and the
source has strictly more instances. Only `instTwice.insts.Nodup` fails. -/
theorem insts_need_nodup :
    wf instTwice ∧ ¬ instTwice.insts.Nodup ∧ instTwice.rules.Nodup ∧ instTwice.reqs.Nodup ∧
    Clean instOnce ∧ Nonempty (Iso instTwice instOnce) ∧
    instOnce.insts.length < instTwice.insts.length :=
  ⟨by decide, by decide, by decide, by decide, by decide, ⟨instTwiceIso⟩, by decide⟩

/-- `insts_le` needs its well-formedness hypothesis: `instOutside` is duplicate-free and
not well formed, `instOnce` is clean, the two are related, and the source has strictly
more instances. -/
theorem insts_need_wf :
    Dupfree instOutside ∧ ¬ wf instOutside ∧ Clean instOnce ∧
    Nonempty (Iso instOutside instOnce) ∧
    instOnce.insts.length < instOutside.insts.length :=
  ⟨by decide, by decide, by decide, ⟨instOutsideIso⟩, by decide⟩

/-- `rules_le` needs its duplicate-freeness hypothesis; only `ruleTwice.rules.Nodup`
fails. -/
theorem rules_need_nodup :
    wf ruleTwice ∧ ruleTwice.insts.Nodup ∧ ¬ ruleTwice.rules.Nodup ∧ ruleTwice.reqs.Nodup ∧
    Clean ruleOnce ∧ Nonempty (Iso ruleTwice ruleOnce) ∧
    ruleOnce.rules.length < ruleTwice.rules.length :=
  ⟨by decide, by decide, by decide, by decide, by decide, ⟨ruleTwiceIso⟩, by decide⟩

/-- `rules_le` needs its well-formedness hypothesis. -/
theorem rules_need_wf :
    Dupfree ruleOutside ∧ ¬ wf ruleOutside ∧ Clean ruleOnce ∧
    Nonempty (Iso ruleOutside ruleOnce) ∧
    ruleOnce.rules.length < ruleOutside.rules.length :=
  ⟨by decide, by decide, by decide, ⟨ruleOutsideIso⟩, by decide⟩

/-- `reqs_le` needs its duplicate-freeness hypothesis; only `reqTwice.reqs.Nodup` fails. -/
theorem reqs_need_nodup :
    wf reqTwice ∧ reqTwice.insts.Nodup ∧ reqTwice.rules.Nodup ∧ ¬ reqTwice.reqs.Nodup ∧
    Clean reqOnce ∧ Nonempty (Iso reqTwice reqOnce) ∧
    reqOnce.reqs.length < reqTwice.reqs.length :=
  ⟨by decide, by decide, by decide, by decide, by decide, ⟨reqTwiceIso⟩, by decide⟩

/-- `reqs_le` needs its well-formedness hypothesis: a requirement in the wrong order is
carried by sorting onto one the target already has. -/
theorem reqs_need_wf :
    Dupfree reqReversed ∧ ¬ wf reqReversed ∧ Clean reqOnce ∧
    Nonempty (Iso reqReversed reqOnce) ∧
    reqOnce.reqs.length < reqReversed.reqs.length :=
  ⟨by decide, by decide, by decide, ⟨reqReversedIso⟩, by decide⟩

/-- WdpBatch11's Boolean cleanness reads duplicate-freeness only. `instOutside` and
`instOnce` both pass it and are related, with different element counts; so it cannot
replace `Clean` in `size_iso`. `instTwice` fails it. -/
theorem bool_cleanness_lacks_wf :
    isCleanRegimeBool instOutside = true ∧ isCleanRegimeBool instOnce = true ∧
    Nonempty (Iso instOutside instOnce) ∧ rungElems instOutside ≠ rungElems instOnce ∧
    isCleanRegimeBool instTwice = false :=
  ⟨by decide, by decide, ⟨instOutsideIso⟩, by decide, by decide⟩

/-! ## 5. Derivability, separability and collapse across the isomorphism -/

/-- The image of an instance: form by the form map, every argument by the datum map. -/
def Iso.imap {r s : RungRegime} (σ : Iso r s) (i : Nat × List Nat) : Nat × List Nat :=
  (σ.fmap i.1, i.2.map σ.dmap)

/-- The image of a context: form by the form map, every filled slot by the datum map,
every hole kept a hole. -/
def Iso.cmap {r s : RungRegime} (σ : Iso r s) (c : RungCtx) : RungCtx :=
  ⟨σ.fmap c.form, c.slots.map (Option.map σ.dmap)⟩

/-- Plugging the image of a datum into the image of a context gives the image of the
plugged instance. -/
theorem plug_cmap {r s : RungRegime} (σ : Iso r s) (c : RungCtx) (d : Nat) :
    plugCtx (σ.cmap c) (σ.dmap d) = σ.imap (plugCtx c d) := by
  show (σ.fmap c.form, (c.slots.map (Option.map σ.dmap)).map (fun sl => sl.getD (σ.dmap d))) =
    (σ.fmap c.form, (c.slots.map (fun sl => sl.getD d)).map σ.dmap)
  rw [List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro sl _
  cases sl <;> rfl

/-- The image of a well-formed context of the source is a well-formed context of the
target. -/
theorem wfCtx_cmap {r s : RungRegime} (σ : Iso r s) {c : RungCtx} (hc : wfCtx r c) :
    wfCtx s (σ.cmap c) := by
  obtain ⟨hf, hlen, hhole, hslots⟩ := hc
  refine ⟨σ.fmap_lt c.form hf, ?_, ?_, ?_⟩
  · show (c.slots.map (Option.map σ.dmap)).length = s.forms.getD (σ.fmap c.form) 0
    rw [List.length_map, σ.arity c.form hf]
    exact hlen
  · exact List.mem_map.mpr ⟨none, hhole, rfl⟩
  · intro t ht
    obtain ⟨u, hu, hut⟩ := List.mem_map.mp ht
    cases u with
    | none => rw [← hut]; trivial
    | some x => rw [← hut]; exact σ.dmap_lt x (hslots (some x) hu)

/-- Carrying a well-formed context forward and then back along the inverse isomorphism
returns it. With `wfCtx_cmap` for `σ` and `σ.symm`, the context image is a bijection
between the well-formed contexts of the two regimes. -/
theorem cmap_symm_cmap {r s : RungRegime} (σ : Iso r s) {c : RungCtx} (hc : wfCtx r c) :
    σ.symm.cmap (σ.cmap c) = c := by
  obtain ⟨hf, _, _, hslots⟩ := hc
  cases c with
  | mk f sl =>
    have h1 : σ.finv (σ.fmap f) = f := σ.finv_fmap f hf
    have h2 : (sl.map (Option.map σ.dmap)).map (Option.map σ.dinv) = sl := by
      rw [List.map_map]
      have h3 : sl.map (Option.map σ.dinv ∘ Option.map σ.dmap) = sl.map id := by
        apply List.map_congr_left
        intro t ht
        cases t with
        | none => rfl
        | some x =>
          show some (σ.dinv (σ.dmap x)) = some x
          rw [σ.dinv_dmap x (hslots (some x) ht)]
      rw [h3, List.map_id]
    show RungCtx.mk (σ.finv (σ.fmap f)) ((sl.map (Option.map σ.dmap)).map (Option.map σ.dinv)) =
      RungCtx.mk f sl
    rw [h1, h2]

/-- Derivability is carried forward by the maps, for every instance. -/
theorem derivable_fwd {r s : RungRegime} (σ : Iso r s) {i : Nat × List Nat}
    (h : derivableRung r i) : derivableRung s (σ.imap i) := by
  cases h with
  | inl h => exact Or.inl (σ.insts_fwd i h)
  | inr h => exact Or.inr (σ.rules_fwd i.1 h)

/-- For an instance whose form and arguments are admitted, derivability in the source is
derivability of its image in the target. -/
theorem derivable_imap {r s : RungRegime} (σ : Iso r s) {i : Nat × List Nat}
    (hf : i.1 < r.forms.length) (ha : ∀ a ∈ i.2, a < r.data) :
    derivableRung r i ↔ derivableRung s (σ.imap i) := by
  constructor
  · exact derivable_fwd σ
  · intro h
    have hff : σ.finv (σ.fmap i.1) = i.1 := σ.finv_fmap i.1 hf
    have hargs : (i.2.map σ.dmap).map σ.dinv = i.2 :=
      map_inv σ.dmap σ.dinv i.2 (fun a h' => σ.dinv_dmap a (ha a h'))
    cases h with
    | inl h =>
      have h' : (σ.finv (σ.fmap i.1), (i.2.map σ.dmap).map σ.dinv) ∈ r.insts :=
        σ.insts_bwd _ h
      rw [hff, hargs] at h'
      exact Or.inl h'
    | inr h =>
      have h' : σ.finv (σ.fmap i.1) ∈ r.rules := σ.rules_bwd _ h
      rw [hff] at h'
      exact Or.inr h'

/-- For a well-formed context and an admitted datum, the plugging is derivable in the
source exactly when the carried plugging is derivable in the target. -/
theorem derivable_cmap {r s : RungRegime} (σ : Iso r s) {c : RungCtx} (hc : wfCtx r c)
    {d : Nat} (hd : d < r.data) :
    derivableRung r (plugCtx c d) ↔ derivableRung s (plugCtx (σ.cmap c) (σ.dmap d)) := by
  rw [plug_cmap]
  exact derivable_imap σ hc.1 (plug_args_lt hc hd)

/-- Separability of two admitted data is carried to their images: the witnessing context
is carried by the context image. -/
theorem separable_fwd {r s : RungRegime} (σ : Iso r s) {d d' : Nat}
    (hd : d < r.data) (hd' : d' < r.data) (h : separable r d d') :
    separable s (σ.dmap d) (σ.dmap d') := by
  obtain ⟨c, hc, hne⟩ := h
  refine ⟨σ.cmap c, wfCtx_cmap σ hc, ?_⟩
  rw [← derivable_cmap σ hc hd, ← derivable_cmap σ hc hd']
  exact hne

/-- Two admitted data are separable in the source exactly when their images are separable
in the target. No well-formedness or duplicate-freeness hypothesis on either regime. -/
theorem separable_iso {r s : RungRegime} (σ : Iso r s) {d d' : Nat}
    (hd : d < r.data) (hd' : d' < r.data) :
    separable r d d' ↔ separable s (σ.dmap d) (σ.dmap d') := by
  constructor
  · exact separable_fwd σ hd hd'
  · intro h
    have key := separable_fwd σ.symm (σ.dmap_lt d hd) (σ.dmap_lt d' hd') h
    have e1 : σ.symm.dmap (σ.dmap d) = d := σ.dinv_dmap d hd
    have e2 : σ.symm.dmap (σ.dmap d') = d' := σ.dinv_dmap d' hd'
    rw [e1, e2] at key
    exact key

/-- Two admitted data are collapsed in the source exactly when their images are collapsed
in the target. No well-formedness or duplicate-freeness hypothesis on either regime. -/
theorem collapsed_iso {r s : RungRegime} (σ : Iso r s) {d d' : Nat}
    (hd : d < r.data) (hd' : d' < r.data) :
    collapsed r d d' ↔ collapsed s (σ.dmap d) (σ.dmap d') := by
  rw [collapsed_iff_not_separable, collapsed_iff_not_separable, separable_iso σ hd hd']

/-- Two data, one unary form, one instance on the first datum. -/
def twoPoint : RungRegime := ⟨2, [1], [(0, [0])], [], []⟩

/-- An isomorphism of `twoPoint` with itself that is the identity on the admitted ranges
and sends every other datum index and every form index to `0`. -/
def foldOutside : Iso twoPoint twoPoint :=
  ⟨fun d => if d = 1 then 1 else 0, id, fun _ => 0, id, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

/-! ## 6. Demands, holding two and exhaustion across the isomorphism -/

/-- Separability does not depend on the order of the pair. -/
theorem separable_symm {r : RungRegime} {d d' : Nat} :
    separable r d d' ↔ separable r d' d :=
  ⟨fun ⟨c, hc, hne⟩ => ⟨c, hc, fun h => hne h.symm⟩,
   fun ⟨c, hc, hne⟩ => ⟨c, hc, fun h => hne h.symm⟩⟩

/-- Collapse does not depend on the order of the pair. -/
theorem collapsed_symm {r : RungRegime} {d d' : Nat} :
    collapsed r d d' ↔ collapsed r d' d :=
  ⟨fun h c hc => (h c hc).symm, fun h c hc => (h c hc).symm⟩

/-- Honour of a label by a regime at a pair: `apart` by separability, `same` by collapse,
`free` always. -/
def honour (r : RungRegime) (l : StakeLabel) (i j : Nat) : Prop :=
  match l with
  | .apart => separable r i j
  | .same => collapsed r i j
  | .free => True

/-- A demand of the stake at a regime: an ordered pair of admitted data whose label the
regime does not honour. -/
def Demand (S : Stake) (r : RungRegime) (i j : Nat) : Prop :=
  i < j ∧ j < r.data ∧ ¬ honour r (S i j) i j

/-- The regime carries a demand at some pair. -/
def HasDemand (S : Stake) (r : RungRegime) : Prop :=
  ∃ i j, Demand S r i j

/-- A demand sits at a pair the stake does not label `free`. -/
theorem demand_label_ne_free {S : Stake} {r : RungRegime} {i j : Nat}
    (h : Demand S r i j) : S i j ≠ StakeLabel.free := by
  intro hfree
  have hno := h.2.2
  rw [hfree] at hno
  exact hno trivial

/-- Honour of a label does not depend on the order of the pair. -/
theorem honour_symm (r : RungRegime) (l : StakeLabel) (i j : Nat) :
    honour r l i j ↔ honour r l j i := by
  cases l with
  | apart => exact separable_symm
  | same => exact collapsed_symm
  | free => exact Iff.rfl

/-- Honour of one label at two admitted data is honour of that label at their images. -/
theorem honour_iso {r s : RungRegime} (σ : Iso r s) (l : StakeLabel) {i j : Nat}
    (hi : i < r.data) (hj : j < r.data) :
    honour r l i j ↔ honour s l (σ.dmap i) (σ.dmap j) := by
  cases l with
  | apart => exact separable_iso σ hi hj
  | same => exact collapsed_iso σ hi hj
  | free => exact Iff.rfl

/-- A stake is uniform when one label sits on every pair of distinct indices. -/
def Uniform (S : Stake) : Prop :=
  ∃ l, IsUniformStake S l

/-- An isomorphism keeps the labels of a stake when every admitted pair, carried by the
datum map and put in order, keeps its label. -/
def LabelPreserved (S : Stake) {r s : RungRegime} (σ : Iso r s) : Prop :=
  ∀ i j, i < j → j < r.data →
    (σ.dmap i < σ.dmap j → S (σ.dmap i) (σ.dmap j) = S i j) ∧
    (σ.dmap j < σ.dmap i → S (σ.dmap j) (σ.dmap i) = S i j)

/-- Every isomorphism keeps the labels of a uniform stake. -/
theorem uniform_preserved {S : Stake} (hu : Uniform S) {r s : RungRegime} (σ : Iso r s) :
    LabelPreserved S σ := by
  obtain ⟨l, hl⟩ := hu
  intro i j hij _
  refine ⟨fun hlt => ?_, fun hgt => ?_⟩
  · rw [hl _ _ (Nat.ne_of_lt hlt), hl i j (Nat.ne_of_lt hij)]
  · rw [hl _ _ (Nat.ne_of_lt hgt), hl i j (Nat.ne_of_lt hij)]

/-- A demand at `(i, j)` is carried, along an isomorphism that keeps the stake's labels, to
a demand at the image pair put in order. -/
theorem demand_transport (S : Stake) {r s : RungRegime} (σ : Iso r s)
    (hp : LabelPreserved S σ) {i j : Nat} (hd : Demand S r i j) :
    Demand S s (sortPair (σ.dmap i, σ.dmap j)).1 (sortPair (σ.dmap i, σ.dmap j)).2 := by
  obtain ⟨hij, hj, hno⟩ := hd
  have hi : i < r.data := Nat.lt_trans hij hj
  have hne : σ.dmap i ≠ σ.dmap j := fun e => Nat.ne_of_lt hij (dmap_inj σ hi hj e)
  cases Nat.lt_or_gt_of_ne hne with
  | inl hlt =>
    have e : sortPair (σ.dmap i, σ.dmap j) = (σ.dmap i, σ.dmap j) :=
      if_pos (Nat.le_of_lt hlt)
    rw [e]
    refine ⟨hlt, σ.dmap_lt j hj, ?_⟩
    show ¬ honour s (S (σ.dmap i) (σ.dmap j)) (σ.dmap i) (σ.dmap j)
    rw [(hp i j hij hj).1 hlt, ← honour_iso σ _ hi hj]
    exact hno
  | inr hgt =>
    have e : sortPair (σ.dmap i, σ.dmap j) = (σ.dmap j, σ.dmap i) :=
      if_neg (Nat.not_le_of_gt hgt)
    rw [e]
    refine ⟨hgt, σ.dmap_lt i hi, ?_⟩
    show ¬ honour s (S (σ.dmap j) (σ.dmap i)) (σ.dmap j) (σ.dmap i)
    rw [(hp i j hij hj).2 hgt, honour_symm, ← honour_iso σ _ hi hj]
    exact hno

/-- Carrying a demand maps forward along an isomorphism that keeps the stake's labels. -/
theorem hasDemand_fwd {S : Stake} {r s : RungRegime} (σ : Iso r s)
    (hp : LabelPreserved S σ) (hd : HasDemand S r) : HasDemand S s := by
  obtain ⟨i, j, hdem⟩ := hd
  exact ⟨_, _, demand_transport S σ hp hdem⟩

/-- Under a uniform stake, two related regimes both carry a demand or both carry none. -/
theorem hasDemand_iso_of_uniform {S : Stake} (hu : Uniform S) {r s : RungRegime}
    (σ : Iso r s) : HasDemand S r ↔ HasDemand S s :=
  ⟨hasDemand_fwd σ (uniform_preserved hu σ), hasDemand_fwd σ.symm (uniform_preserved hu σ.symm)⟩

/-- The free stake and the all-apart stake of WdpBatch10 are uniform. -/
theorem uniform_inhabited : Uniform freeStake ∧ Uniform allApartStake := by
  refine ⟨⟨StakeLabel.free, fun _ _ _ => rfl⟩, ⟨StakeLabel.apart, fun i j hij => ?_⟩⟩
  have hb : (i == j) = false := beq_false_of_ne hij
  show (if (i == j) = true then StakeLabel.free else StakeLabel.apart) = StakeLabel.apart
  rw [hb]
  rfl

/-- A regime with at most one datum carries no demand, under any stake. -/
theorem no_demand_below_two (S : Stake) {r : RungRegime} (h : r.data ≤ 1) :
    ¬ HasDemand S r := by
  intro ⟨i, j, hij, hj, _⟩
  omega

/-- `baseR2L` (two data, no form) carries a demand under the all-apart stake and none under
the free stake. -/
theorem demand_instances :
    HasDemand allApartStake baseR2L ∧ ¬ HasDemand freeStake baseR2L := by
  refine ⟨⟨0, 1, by decide, by decide, ?_⟩, ?_⟩
  · intro ⟨c, hc, _⟩
    exact absurd hc.1 (Nat.not_lt_zero _)
  · intro ⟨i, j, _, _, hno⟩
    exact hno trivial

/-- Three data, one unary form, one instance on datum `0`: the regime `isoHistoryA` of
WdpBatch10 reaches. -/
def swapA : RungRegime := ⟨3, [1], [(0, [0])], [], []⟩
/-- The same with the instance on datum `2`: the regime `isoHistoryB` reaches. -/
def swapB : RungRegime := ⟨3, [1], [(0, [2])], [], []⟩

/-- The exchange of the data `0` and `2`. -/
def swap02 (d : Nat) : Nat :=
  if d = 0 then 2 else if d = 2 then 0 else d

/-- `swapA` and `swapB` are related by exchanging the data `0` and `2`. -/
def swapIso : Iso swapA swapB :=
  ⟨swap02, swap02, id, id, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

/-- `swapA` and `swapB` are two different clean regimes, reached from `genesisRegime` by
`isoHistoryA` and `isoHistoryB`, with element count `5` each (as `size_iso` gives, with
`swapIso`). -/
theorem swap_pair_clean :
    Clean swapA ∧ Clean swapB ∧ swapA ≠ swapB ∧
    replayRung isoHistoryA genesisRegime = some swapA ∧
    replayRung isoHistoryB genesisRegime = some swapB ∧
    rungElems swapA = 5 ∧ rungElems swapB = 5 := by
  decide

/-- A regime whose only form is unary has one well-formed context, `⟨0, [none]⟩`. -/
theorem ctx_of_single_unary {r : RungRegime} (hf : r.forms = [1]) {c : RungCtx}
    (hc : wfCtx r c) : c = ⟨0, [none]⟩ := by
  obtain ⟨h1, h2, h3, _⟩ := hc
  cases c with
  | mk f sl =>
    rw [hf] at h1 h2
    have hf0 : f = 0 := by
      have h : f < 1 := h1
      omega
    subst hf0
    have hl : sl.length = 1 := h2
    cases sl with
    | nil => cases hl
    | cons x xs =>
      cases xs with
      | nil =>
        have hx : none = x := List.mem_singleton.mp h3
        rw [← hx]
      | cons y ys =>
        simp only [List.length_cons] at hl
        omega

/-- Negative fixture for `Uniform`: `swapA` and `swapB` are related, and under the
non-uniform `indexReader12Stake` the first carries a demand and the second carries none, in
the context reading and in WdpBatch10's Boolean reading. With `hasDemand_iso_of_uniform`
this also states that the stake is not uniform. -/
theorem uniform_needed :
    Nonempty (Iso swapA swapB) ∧
    HasDemand indexReader12Stake swapA ∧ ¬ HasDemand indexReader12Stake swapB ∧
    hasDemandBool indexReader12Stake swapA = true ∧
    hasDemandBool indexReader12Stake swapB = false ∧
    ¬ Uniform indexReader12Stake := by
  have hA : HasDemand indexReader12Stake swapA := by
    refine ⟨1, 2, by decide, by decide, ?_⟩
    show ¬ separable swapA 1 2
    intro ⟨c, hc, hne⟩
    have hc0 := ctx_of_single_unary rfl hc
    subst hc0
    exact hne (by decide)
  have hB : ¬ HasDemand indexReader12Stake swapB := by
    intro ⟨i, j, hij, hj, hno⟩
    have key : ∀ b, b < 3 → ∀ a, a < b →
        (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) := by decide
    have h3 := key j hj i hij
    rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hno trivial
    · exact hno trivial
    · exact hno ⟨⟨0, [none]⟩, by decide, by decide⟩
  exact ⟨⟨swapIso⟩, hA, hB, by decide, by decide,
    fun hu => hB ((hasDemand_iso_of_uniform hu swapIso).mp hA)⟩

/-- A Boolean search over `0, …, n - 1` equals the search over `0, …, m - 1` when a map
with a right inverse carries the first range onto the second and matches the tests. -/
theorem any_range_of_inv {n m : Nat} (f g : Nat → Nat) (p q : Nat → Bool)
    (hf : ∀ i, i < n → f i < m) (hg : ∀ j, j < m → g j < n)
    (hfg : ∀ j, j < m → f (g j) = j) (hpq : ∀ i, i < n → p i = q (f i)) :
    (List.range n).any p = (List.range m).any q := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · intro ⟨i, hi, hpi⟩
    have hi' := List.mem_range.mp hi
    refine ⟨f i, List.mem_range.mpr (hf i hi'), ?_⟩
    rw [← hpq i hi']
    exact hpi
  · intro ⟨j, hj, hqj⟩
    have hj' := List.mem_range.mp hj
    refine ⟨g j, List.mem_range.mpr (hg j hj'), ?_⟩
    rw [hpq (g j) (hg j hj'), hfg j hj']
    exact hqj

/-- The Boolean derivability test of a unary instance on an admitted form and datum is
kept by the maps. The form's arity is not read. -/
theorem unary_derivable_iso {r s : RungRegime} (σ : Iso r s) {f i : Nat}
    (hf : f < r.forms.length) (hi : i < r.data) :
    decide (derivableRung r (f, [i])) = decide (derivableRung s (σ.fmap f, [σ.dmap i])) :=
  decide_eq_decide.mpr (derivable_imap σ (i := (f, [i])) hf
    (fun a ha => by rw [List.mem_singleton.mp ha]; exact hi))

/-- WdpBatch10's Boolean unary separation of two admitted data is kept by the maps. -/
theorem unarySeparated_iso {r s : RungRegime} (σ : Iso r s) {i j : Nat}
    (hi : i < r.data) (hj : j < r.data) :
    unarySeparatedBool r i j = unarySeparatedBool s (σ.dmap i) (σ.dmap j) :=
  any_range_of_inv σ.fmap σ.finv
    (fun f => decide (derivableRung r (f, [i])) != decide (derivableRung r (f, [j])))
    (fun f => decide (derivableRung s (f, [σ.dmap i])) != decide (derivableRung s (f, [σ.dmap j])))
    σ.fmap_lt σ.finv_lt σ.fmap_finv
    (fun f hf => by
      show (decide (derivableRung r (f, [i])) != decide (derivableRung r (f, [j]))) =
        (decide (derivableRung s (σ.fmap f, [σ.dmap i])) !=
          decide (derivableRung s (σ.fmap f, [σ.dmap j])))
      rw [unary_derivable_iso σ hf hi, unary_derivable_iso σ hf hj])

/-- WdpBatch11's `holdsTwoBool` takes one value on related regimes. -/
theorem holdsTwoBool_iso {r s : RungRegime} (σ : Iso r s) :
    holdsTwoBool r = holdsTwoBool s :=
  any_range_of_inv σ.dmap σ.dinv
    (fun i => (List.range r.data).any (fun j => unarySeparatedBool r i j))
    (fun i => (List.range s.data).any (fun j => unarySeparatedBool s i j))
    σ.dmap_lt σ.dinv_lt σ.dmap_dinv
    (fun i hi => any_range_of_inv σ.dmap σ.dinv
      (fun j => unarySeparatedBool r i j) (fun j => unarySeparatedBool s (σ.dmap i) j)
      σ.dmap_lt σ.dinv_lt σ.dmap_dinv
      (fun _ hj => unarySeparated_iso σ hi hj))

/-- WdpBatch11's `formExhaustedBool` at an admitted form equals its value at the image
form in a related regime. -/
theorem formExhaustedBool_iso {r s : RungRegime} (σ : Iso r s) {f : Nat}
    (hf : f < r.forms.length) :
    formExhaustedBool r f = formExhaustedBool s (σ.fmap f) := by
  have hd : formDistinguishesBool r f = formDistinguishesBool s (σ.fmap f) :=
    any_range_of_inv σ.dmap σ.dinv
      (fun i => (List.range r.data).any (fun j =>
        decide (derivableRung r (f, [i])) != decide (derivableRung r (f, [j]))))
      (fun i => (List.range s.data).any (fun j =>
        decide (derivableRung s (σ.fmap f, [i])) != decide (derivableRung s (σ.fmap f, [j]))))
      σ.dmap_lt σ.dinv_lt σ.dmap_dinv
      (fun i hi => any_range_of_inv σ.dmap σ.dinv
        (fun j => decide (derivableRung r (f, [i])) != decide (derivableRung r (f, [j])))
        (fun j => decide (derivableRung s (σ.fmap f, [σ.dmap i])) !=
          decide (derivableRung s (σ.fmap f, [j])))
        σ.dmap_lt σ.dinv_lt σ.dmap_dinv
        (fun j hj => by
          show (decide (derivableRung r (f, [i])) != decide (derivableRung r (f, [j]))) =
            (decide (derivableRung s (σ.fmap f, [σ.dmap i])) !=
              decide (derivableRung s (σ.fmap f, [σ.dmap j])))
          rw [unary_derivable_iso σ hf hi, unary_derivable_iso σ hf hj]))
  show (!formDistinguishesBool r f) = (!formDistinguishesBool s (σ.fmap f))
  rw [hd]

/-- Under a uniform stake, WdpBatch10's Boolean demand test at two admitted data equals
the test at their images. Unlike `WdpBatch10.uniform_stake_transports_demand_pair`, the
bound and separation hypotheses are not assumed: they come from the isomorphism. -/
theorem demandAtPair_iso_of_uniform {stake : Stake} (hu : Uniform stake)
    {r s : RungRegime} (σ : Iso r s) {i j : Nat} (hi : i < r.data) (hj : j < r.data) :
    demandAtPairBool stake r i j = demandAtPairBool stake s (σ.dmap i) (σ.dmap j) := by
  obtain ⟨L0, hU⟩ := hu
  cases Decidable.em (i = j) with
  | inl hij =>
    subst hij
    have h1 : decide (i < r.data ∧ i < r.data ∧ i ≠ i) = false :=
      decide_eq_false (fun h => h.2.2 rfl)
    have h2 : decide (σ.dmap i < s.data ∧ σ.dmap i < s.data ∧ σ.dmap i ≠ σ.dmap i) = false :=
      decide_eq_false (fun h => h.2.2 rfl)
    simp only [demandAtPairBool, h1, h2, Bool.false_and]
  | inr hij =>
    have hne : σ.dmap i ≠ σ.dmap j := fun e => hij (dmap_inj σ hi hj e)
    have h1 : decide (i < r.data ∧ j < r.data ∧ i ≠ j) = true := decide_eq_true ⟨hi, hj, hij⟩
    have h2 : decide (σ.dmap i < s.data ∧ σ.dmap j < s.data ∧ σ.dmap i ≠ σ.dmap j) = true :=
      decide_eq_true ⟨σ.dmap_lt i hi, σ.dmap_lt j hj, hne⟩
    have hl : honoursLabelBool r L0 i j = honoursLabelBool s L0 (σ.dmap i) (σ.dmap j) := by
      cases L0 with
      | free => rfl
      | apart => exact unarySeparated_iso σ hi hj
      | same =>
        show (!unarySeparatedBool r i j) = (!unarySeparatedBool s (σ.dmap i) (σ.dmap j))
        rw [unarySeparated_iso σ hi hj]
    simp only [demandAtPairBool, h1, h2, hU i j hij, hU _ _ hne, hl]

/-- Under a uniform stake, WdpBatch10's `hasDemandBool` takes one value on related
regimes. -/
theorem hasDemandBool_iso_of_uniform {stake : Stake} (hu : Uniform stake)
    {r s : RungRegime} (σ : Iso r s) :
    hasDemandBool stake r = hasDemandBool stake s :=
  any_range_of_inv σ.dmap σ.dinv
    (fun i => (List.range r.data).any (fun j => demandAtPairBool stake r i j))
    (fun i => (List.range s.data).any (fun j => demandAtPairBool stake s i j))
    σ.dmap_lt σ.dinv_lt σ.dmap_dinv
    (fun i hi => any_range_of_inv σ.dmap σ.dinv
      (fun j => demandAtPairBool stake r i j) (fun j => demandAtPairBool stake s (σ.dmap i) j)
      σ.dmap_lt σ.dinv_lt σ.dmap_dinv
      (fun _ hj => demandAtPair_iso_of_uniform hu σ hi hj))

/-- Some two admitted data are separable. -/
def HoldsTwo (r : RungRegime) : Prop :=
  ∃ d d', d < r.data ∧ d' < r.data ∧ separable r d d'

/-- Related regimes both hold two or both do not. -/
theorem holdsTwo_iso {r s : RungRegime} (σ : Iso r s) : HoldsTwo r ↔ HoldsTwo s := by
  have fwd : ∀ {a b : RungRegime} (τ : Iso a b), HoldsTwo a → HoldsTwo b := by
    intro a b τ ⟨d, d', hd, hd', h⟩
    exact ⟨τ.dmap d, τ.dmap d', τ.dmap_lt d hd, τ.dmap_lt d' hd', separable_fwd τ hd hd' h⟩
  exact ⟨fwd σ, fwd σ.symm⟩

/-- Some well-formed context on form `f` reads two admitted data differently. -/
def Distinguishes (r : RungRegime) (f : Nat) : Prop :=
  ∃ c d d', wfCtx r c ∧ c.form = f ∧ d < r.data ∧ d' < r.data ∧
    ¬ (derivableRung r (plugCtx c d) ↔ derivableRung r (plugCtx c d'))

/-- Every well-formed context on form `f` reads every two admitted data alike. -/
def Exhausted (r : RungRegime) (f : Nat) : Prop :=
  ∀ c, wfCtx r c → c.form = f → ∀ d d', d < r.data → d' < r.data →
    (derivableRung r (plugCtx c d) ↔ derivableRung r (plugCtx c d'))

/-- A form is exhausted exactly when it does not distinguish. -/
theorem exhausted_iff_not_distinguishes (r : RungRegime) (f : Nat) :
    Exhausted r f ↔ ¬ Distinguishes r f := by
  constructor
  · intro h ⟨c, d, d', hc, hf, hd, hd', hne⟩
    exact hne (h c hc hf d d' hd hd')
  · intro h c hc hf d d' hd hd'
    cases Decidable.em (derivableRung r (plugCtx c d) ↔ derivableRung r (plugCtx c d')) with
    | inl e => exact e
    | inr e => exact absurd ⟨c, d, d', hc, hf, hd, hd', e⟩ h

/-- A regime holds two exactly when some form distinguishes. -/
theorem holdsTwo_iff_distinguishes (r : RungRegime) :
    HoldsTwo r ↔ ∃ f, Distinguishes r f := by
  constructor
  · intro ⟨d, d', hd, hd', c, hc, hne⟩
    exact ⟨c.form, c, d, d', hc, rfl, hd, hd', hne⟩
  · intro ⟨_, c, d, d', hc, _, hd, hd', hne⟩
    exact ⟨d, d', hd, hd', c, hc, hne⟩

/-- A distinguishing form is carried to a distinguishing form. -/
theorem distinguishes_fwd {r s : RungRegime} (σ : Iso r s) {f : Nat}
    (h : Distinguishes r f) : Distinguishes s (σ.fmap f) := by
  obtain ⟨c, d, d', hc, hcf, hd, hd', hne⟩ := h
  refine ⟨σ.cmap c, σ.dmap d, σ.dmap d', wfCtx_cmap σ hc, ?_, σ.dmap_lt d hd,
    σ.dmap_lt d' hd', ?_⟩
  · show σ.fmap c.form = σ.fmap f
    rw [hcf]
  · rw [← derivable_cmap σ hc hd, ← derivable_cmap σ hc hd']
    exact hne

/-- An admitted form distinguishes exactly when its image does. -/
theorem distinguishes_iso {r s : RungRegime} (σ : Iso r s) {f : Nat}
    (hf : f < r.forms.length) : Distinguishes r f ↔ Distinguishes s (σ.fmap f) := by
  constructor
  · exact distinguishes_fwd σ
  · intro h
    have key := distinguishes_fwd σ.symm h
    have e : σ.symm.fmap (σ.fmap f) = f := σ.finv_fmap f hf
    rw [e] at key
    exact key

/-- An admitted form is exhausted exactly when its image is. No hypothesis on either
regime. -/
theorem exhausted_iso {r s : RungRegime} (σ : Iso r s) {f : Nat}
    (hf : f < r.forms.length) : Exhausted r f ↔ Exhausted s (σ.fmap f) := by
  rw [exhausted_iff_not_distinguishes, exhausted_iff_not_distinguishes,
    distinguishes_iso σ hf]

/-- A form carrying a uniform rule is exhausted. -/
theorem exhausted_of_rule {r : RungRegime} {f : Nat} (h : f ∈ r.rules) : Exhausted r f := by
  intro c _ hf d d' _ _
  have hr : c.form ∈ r.rules := by rw [hf]; exact h
  exact ⟨fun _ => Or.inr hr, fun _ => Or.inr hr⟩

/-- A form on which no admitted instance lies is exhausted. -/
theorem exhausted_of_no_inst {r : RungRegime} {f : Nat} (h : ∀ p ∈ r.insts, p.1 ≠ f) :
    Exhausted r f := by
  intro c _ hf d d' _ _
  have key : ∀ x, derivableRung r (plugCtx c x) ↔ c.form ∈ r.rules := by
    intro x
    constructor
    · intro hx
      cases hx with
      | inl hx => exact absurd hf (h _ hx)
      | inr hx => exact hx
    · intro hx
      exact Or.inr hx
  exact (key d).trans (key d').symm

/-- Every form of a regime with at most one datum is exhausted. -/
theorem exhausted_of_le_one {r : RungRegime} (h : r.data ≤ 1) (f : Nat) : Exhausted r f := by
  intro c _ _ d d' hd hd'
  have e1 : d = 0 := by omega
  have e2 : d' = 0 := by omega
  rw [e1, e2]

/-- Negative fixture for the admittedness hypotheses of `separable_iso` and
`exhausted_iso`, on `twoPoint` with `foldOutside`. The datum `5` is not admitted:
`0` and `5` are separable and their images are not. The form `5` is not admitted: it is
exhausted and its image, form `0`, is not. -/
theorem transport_needs_admitted :
    separable twoPoint 0 5 ∧
    ¬ separable twoPoint (foldOutside.dmap 0) (foldOutside.dmap 5) ∧
    Exhausted twoPoint 5 ∧ ¬ Exhausted twoPoint (foldOutside.fmap 5) := by
  refine ⟨⟨⟨0, [none]⟩, by decide, by decide⟩, ?_, ?_, ?_⟩
  · exact fun h => separable_ne h (by decide)
  · intro c hc hf
    have h1 : c.form < 1 := hc.1
    omega
  · show ¬ Exhausted twoPoint 0
    intro he
    exact absurd (he ⟨0, [none]⟩ (by decide) rfl 0 1 (by decide) (by decide)) (by decide)

/-- Instances of the predicates of this section: a form with a rule is exhausted; form `0`
of `swapA` distinguishes, so it is not exhausted and `swapA` holds two, as does the related
`swapB`; `baseR2L` does not hold two; the Boolean readings on the same regimes. -/
theorem exhaustion_instances :
    Exhausted ruleOnce 0 ∧ Distinguishes swapA 0 ∧ ¬ Exhausted swapA 0 ∧
    HoldsTwo swapA ∧ HoldsTwo swapB ∧ ¬ HoldsTwo baseR2L ∧
    holdsTwoBool swapA = true ∧ holdsTwoBool baseR2L = false ∧
    formExhaustedBool swapA 0 = false ∧ formExhaustedBool swapB 0 = false := by
  have hD : Distinguishes swapA 0 :=
    ⟨⟨0, [none]⟩, 0, 1, by decide, rfl, by decide, by decide, by decide⟩
  have hT : HoldsTwo swapA := (holdsTwo_iff_distinguishes swapA).mpr ⟨0, hD⟩
  refine ⟨exhausted_of_rule (List.mem_singleton.mpr rfl), hD,
    fun he => (exhausted_iff_not_distinguishes swapA 0).mp he hD, hT,
    (holdsTwo_iso swapIso).mp hT, ?_, by decide, by decide, by decide, by decide⟩
  intro ⟨_, _, _, _, c, hc, _⟩
  exact absurd hc.1 (Nat.not_lt_zero _)

/-- On a well-formed regime, WdpBatch10's Boolean unary separation gives separability:
the separating unary instance fixes the form's arity at one, so `⟨f, [none]⟩` is a
well-formed context. -/
theorem unarySeparated_separable {r : RungRegime} (hwf : wf r) {i j : Nat}
    (h : unarySeparatedBool r i j = true) : separable r i j := by
  unfold unarySeparatedBool at h
  obtain ⟨f, hf, hne⟩ := List.any_eq_true.mp h
  have hfl : f < r.forms.length := List.mem_range.mp hf
  have hiff : ¬ (derivableRung r (f, [i]) ↔ derivableRung r (f, [j])) := by
    intro e
    rw [decide_eq_decide.mpr e] at hne
    cases hd : decide (derivableRung r (f, [j])) with
    | true => rw [hd] at hne; cases hne
    | false => rw [hd] at hne; cases hne
  have hmem : (f, [i]) ∈ r.insts ∨ (f, [j]) ∈ r.insts := by
    cases Decidable.em ((f, [i]) ∈ r.insts) with
    | inl h1 => exact Or.inl h1
    | inr h1 =>
      cases Decidable.em ((f, [j]) ∈ r.insts) with
      | inl h2 => exact Or.inr h2
      | inr h2 =>
        exact absurd
          ⟨fun hd => hd.elim (fun hm => absurd hm h1) Or.inr,
           fun hd => hd.elim (fun hm => absurd hm h2) Or.inr⟩ hiff
  have har : 1 = r.forms.getD f 0 := by
    cases hmem with
    | inl h1 => exact (hwf.1 _ h1).2.1
    | inr h2 => exact (hwf.1 _ h2).2.1
  exact ⟨⟨f, [none]⟩,
    ⟨hfl, har, List.mem_singleton.mpr rfl,
      fun sl hs => by rw [List.mem_singleton.mp hs]; trivial⟩, hiff⟩

/-- One binary form with the instance `(0, [0, 0])`. -/
def binaryForm : RungRegime := ⟨2, [2], [(0, [0, 0])], [], []⟩
/-- One binary form with a one-argument instance on it; not well formed. -/
def unaryOnBinary : RungRegime := ⟨2, [2], [(0, [0])], [], []⟩

/-- The two readings of separation differ in both directions. `binaryForm` is well formed
and its data are separable by `⟨0, [none, none]⟩`, yet the Boolean unary reading is
`false`: the converse of `unarySeparated_separable` fails. `unaryOnBinary` is not well
formed, its Boolean unary reading is `true`, and its data are not separable: the
well-formedness hypothesis of `unarySeparated_separable` cannot be dropped. -/
theorem unary_reading_differs :
    wf binaryForm ∧ separable binaryForm 0 1 ∧ unarySeparatedBool binaryForm 0 1 = false ∧
    ¬ wf unaryOnBinary ∧ unarySeparatedBool unaryOnBinary 0 1 = true ∧
    ¬ separable unaryOnBinary 0 1 := by
  refine ⟨by decide, ⟨⟨0, [none, none]⟩, by decide, by decide⟩, by decide, by decide,
    by decide, ?_⟩
  intro ⟨c, hc, hne⟩
  apply hne
  have key : ∀ d, ¬ derivableRung unaryOnBinary (plugCtx c d) := by
    intro d hd
    cases hd with
    | inl hm =>
      have e : plugCtx c d = (0, [0]) := List.mem_singleton.mp hm
      have hl : (plugCtx c d).2.length = c.slots.length := List.length_map _
      rw [e] at hl
      have h1 : c.form < 1 := hc.1
      have hf0 : c.form = 0 := by omega
      have h2 := hc.2.1
      rw [hf0] at h2
      have h2' : c.slots.length = 2 := h2
      rw [h2'] at hl
      cases hl
    | inr hm => cases hm
  exact ⟨fun hd => absurd hd (key 0), fun hd => absurd hd (key 1)⟩

/-! ## 7. Accepted steps keep a regime well formed and clean -/

/-- Inversion of `stepRung`: an accepted event is one of the six kinds, its guard holds,
and the regime after is the stated update. -/
theorem step_cases {r r' : RungRegime} {e : RungEvent} (h : stepRung r e = some r') :
    (∃ t, e = .supply t ∧ r' = r) ∨
    (e = .admitDatum ∧ r' = { r with data := r.data + 1 }) ∨
    (∃ a, e = .admitForm a ∧ 1 ≤ a ∧ r' = { r with forms := r.forms ++ [a] }) ∨
    (∃ f args, e = .admitInst f args ∧
      (f < r.forms.length ∧ args.length = r.forms.getD f 0 ∧ ∀ x ∈ args, x < r.data) ∧
      r' = { r with insts := insertNew r.insts (f, args) }) ∨
    (∃ f, e = .admitRuleAll f ∧ f < r.forms.length ∧
      r' = { r with rules := insertNew r.rules f }) ∨
    (∃ i j, e = .impose i j ∧ (i < j ∧ j < r.data) ∧
      r' = { r with reqs := insertNew r.reqs (i, j) }) := by
  cases e with
  | supply t => exact Or.inl ⟨t, rfl, (Option.some.inj h).symm⟩
  | admitDatum => exact Or.inr (Or.inl ⟨rfl, (Option.some.inj h).symm⟩)
  | admitForm a =>
    simp only [stepRung] at h
    cases Decidable.em (1 ≤ a) with
    | inl hc =>
      rw [if_pos hc] at h
      exact Or.inr (Or.inr (Or.inl ⟨a, rfl, hc, (Option.some.inj h).symm⟩))
    | inr hc => rw [if_neg hc] at h; cases h
  | admitInst f args =>
    simp only [stepRung] at h
    cases Decidable.em (f < r.forms.length ∧ args.length = r.forms.getD f 0 ∧
        (∀ x ∈ args, x < r.data)) with
    | inl hc =>
      rw [if_pos hc] at h
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨f, args, rfl, hc, (Option.some.inj h).symm⟩)))
    | inr hc => rw [if_neg hc] at h; cases h
  | admitRuleAll f =>
    simp only [stepRung] at h
    cases Decidable.em (f < r.forms.length) with
    | inl hc =>
      rw [if_pos hc] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨f, rfl, hc, (Option.some.inj h).symm⟩))))
    | inr hc => rw [if_neg hc] at h; cases h
  | impose i j =>
    simp only [stepRung] at h
    cases Decidable.em (i < j ∧ j < r.data) with
    | inl hc =>
      rw [if_pos hc] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, rfl, hc, (Option.some.inj h).symm⟩))))
    | inr hc => rw [if_neg hc] at h; cases h

/-- Membership after WdpBatch9's deduplicating insertion. -/
theorem mem_insertNew {α : Type} [DecidableEq α] {l : List α} {a x : α} :
    x ∈ insertNew l a ↔ x ∈ l ∨ x = a := by
  unfold insertNew
  cases Decidable.em (a ∈ l) with
  | inl h =>
    rw [if_pos h]
    constructor
    · exact Or.inl
    · intro hx
      cases hx with
      | inl hx => exact hx
      | inr hx => exact hx ▸ h
  | inr h =>
    rw [if_neg h, List.mem_append, List.mem_singleton]

/-- Deduplicating insertion keeps a list free of repeated entries. -/
theorem nodup_insertNew {α : Type} [DecidableEq α] {l : List α} (a : α) (h : l.Nodup) :
    (insertNew l a).Nodup := by
  unfold insertNew
  cases Decidable.em (a ∈ l) with
  | inl ha => rw [if_pos ha]; exact h
  | inr ha =>
    rw [if_neg ha, List.nodup_append]
    refine ⟨h, List.pairwise_singleton _ a, ?_⟩
    intro x hx y hy hxy
    rw [List.mem_singleton] at hy
    rw [hxy, hy] at hx
    exact ha hx

/-- Reading a list extended at its end, at an index inside the list. -/
theorem getD_append_lt (l : List Nat) (a : Nat) {i : Nat} (h : i < l.length) :
    (l ++ [a]).getD i 0 = l.getD i 0 := by
  induction l generalizing i with
  | nil => exact absurd h (Nat.not_lt_zero i)
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih (Nat.lt_of_succ_lt_succ h)

/-- Every accepted event keeps a well-formed regime well formed. -/
theorem wf_step {r r' : RungRegime} {e : RungEvent} (hw : wf r)
    (h : stepRung r e = some r') : wf r' := by
  obtain ⟨hi, hru, hrq, hfo⟩ := hw
  rcases step_cases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨a, _, ha, rfl⟩ | ⟨f, args, _, hg, rfl⟩ |
    ⟨f, _, hg, rfl⟩ | ⟨i, j, _, hg, rfl⟩
  · exact ⟨hi, hru, hrq, hfo⟩
  · refine ⟨?_, hru, ?_, hfo⟩
    · intro p hp
      obtain ⟨h1, h2, h3⟩ := hi p hp
      exact ⟨h1, h2, fun x hx => Nat.lt_succ_of_lt (h3 x hx)⟩
    · intro q hq
      obtain ⟨h1, h2⟩ := hrq q hq
      exact ⟨h1, Nat.lt_succ_of_lt h2⟩
  · have hlen : (r.forms ++ [a]).length = r.forms.length + 1 := by
      rw [List.length_append]; rfl
    refine ⟨?_, ?_, hrq, ?_⟩
    · intro p hp
      obtain ⟨h1, h2, h3⟩ := hi p hp
      refine ⟨?_, ?_, h3⟩
      · show p.1 < (r.forms ++ [a]).length
        rw [hlen]; exact Nat.lt_succ_of_lt h1
      · show p.2.length = (r.forms ++ [a]).getD p.1 0
        rw [getD_append_lt r.forms a h1]; exact h2
    · intro g hg
      show g < (r.forms ++ [a]).length
      rw [hlen]; exact Nat.lt_succ_of_lt (hru g hg)
    · intro x hx
      cases List.mem_append.mp hx with
      | inl hx => exact hfo x hx
      | inr hx => rw [List.mem_singleton.mp hx]; exact ha
  · refine ⟨?_, hru, hrq, hfo⟩
    intro p hp
    cases mem_insertNew.mp hp with
    | inl hp => exact hi p hp
    | inr hp => rw [hp]; exact hg
  · refine ⟨hi, ?_, hrq, hfo⟩
    intro g hg'
    cases mem_insertNew.mp hg' with
    | inl hg' => exact hru g hg'
    | inr hg' => rw [hg']; exact hg
  · refine ⟨hi, hru, ?_, hfo⟩
    intro q hq
    cases mem_insertNew.mp hq with
    | inl hq => exact hrq q hq
    | inr hq => rw [hq]; exact hg

/-- Every accepted event keeps the three lists free of repeated entries: the step inserts
through `insertNew`. -/
theorem dupfree_step {r r' : RungRegime} {e : RungEvent} (hd : Dupfree r)
    (h : stepRung r e = some r') : Dupfree r' := by
  obtain ⟨hni, hnr, hnq⟩ := hd
  rcases step_cases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨f, args, _, _, rfl⟩ |
    ⟨f, _, _, rfl⟩ | ⟨i, j, _, _, rfl⟩
  · exact ⟨hni, hnr, hnq⟩
  · exact ⟨hni, hnr, hnq⟩
  · exact ⟨hni, hnr, hnq⟩
  · exact ⟨nodup_insertNew _ hni, hnr, hnq⟩
  · exact ⟨hni, nodup_insertNew _ hnr, hnq⟩
  · exact ⟨hni, hnr, nodup_insertNew _ hnq⟩

/-- Every accepted event keeps the requirement pairs in order: `impose i j` is accepted
only with `i < j`. -/
theorem reqs_sorted_step {r r' : RungRegime} {e : RungEvent}
    (hs : ∀ q ∈ r.reqs, q.1 ≤ q.2) (h : stepRung r e = some r') :
    ∀ q ∈ r'.reqs, q.1 ≤ q.2 := by
  rcases step_cases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
    ⟨_, _, _, rfl⟩ | ⟨i, j, _, hg, rfl⟩
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · intro q hq
    cases mem_insertNew.mp hq with
    | inl hq => exact hs q hq
    | inr hq => rw [hq]; exact Nat.le_of_lt hg.1

/-- Every accepted event keeps a clean regime clean. -/
theorem clean_step {r r' : RungRegime} {e : RungEvent} (hc : Clean r)
    (h : stepRung r e = some r') : Clean r' :=
  ⟨wf_step hc.1 h, dupfree_step hc.2 h⟩

/-- A property kept by every accepted event is kept by every replayed history. -/
theorem replay_invariant (P : RungRegime → Prop)
    (hstep : ∀ r r' e, P r → stepRung r e = some r' → P r') :
    ∀ (h : List RungEvent) (b r : RungRegime), P b → replayRung h b = some r → P r := by
  intro h
  induction h with
  | nil =>
    intro b r hb hr
    have e : b = r := Option.some.inj hr
    rw [← e]; exact hb
  | cons e es ih =>
    intro b r hb hr
    simp only [replayRung, List.foldlM] at hr
    cases hs : stepRung b e with
    | none => rw [hs] at hr; cases hr
    | some u =>
      rw [hs] at hr
      exact ih u r (hstep b u e hb hs) hr

/-- Every regime a history reaches from a well-formed base is well formed. -/
theorem wf_replay (h : List RungEvent) {b r : RungRegime} (hb : wf b)
    (hr : replayRung h b = some r) : wf r :=
  replay_invariant wf (fun _ _ _ hw hs => wf_step hw hs) h b r hb hr

/-- Every regime a history reaches from a clean base is clean. -/
theorem clean_replay (h : List RungEvent) {b r : RungRegime} (hb : Clean b)
    (hr : replayRung h b = some r) : Clean r :=
  replay_invariant Clean (fun _ _ _ hc hs => clean_step hc hs) h b r hb hr

/-- No return to a class, from the isomorphism itself: from a clean regime `s`, if a
history reaches `t` and a further history reaches a regime related to `s`, then `t` has
the element count of `s`. `components_iso` and `clean_replay` discharge the
`sameComponentCounts` hypothesis of
`WdpBatch11.no_return_class_and_recurrence_is_stutter`. -/
theorem no_return_to_class (h₁ h₂ : List RungEvent) {s t u : RungRegime} (hs : Clean s)
    (hr1 : replayRung h₁ s = some t) (hr2 : replayRung h₂ t = some u) (σ : Iso u s) :
    rungElems t = rungElems s :=
  WitnessedDifference.WdpBatch11.no_return_class_and_recurrence_is_stutter h₁ h₂ hr1 hr2
    (components_iso (clean_replay h₂ (clean_replay h₁ hs hr1) hr2) hs σ)

/-- WdpBatch9's three base regimes are clean. -/
theorem base_regimes_clean : Clean genesisRegime ∧ Clean baseR2L ∧ Clean baseR2F := by
  decide

/-- Replay of a concatenated history is replay of the first part followed by replay of the
second from the regime reached. -/
theorem replay_append (h₁ h₂ : List RungEvent) (b : RungRegime) :
    replayRung (h₁ ++ h₂) b = (replayRung h₁ b).bind (fun r => replayRung h₂ r) := by
  induction h₁ generalizing b with
  | nil => rfl
  | cons e es ih =>
    show (e :: (es ++ h₂)).foldlM stepRung b =
      ((e :: es).foldlM stepRung b).bind (fun r => replayRung h₂ r)
    simp only [List.foldlM_cons]
    cases stepRung b e with
    | none => rfl
    | some u => exact ih u

/-! ## 8. First counts along class-matched histories, and supply renaming -/

/-- The regime the prefix of length `k` reaches from the base. For `k` above the length
this is the regime the whole history reaches. -/
def stateAt (h : List RungEvent) (base : RungRegime) (k : Nat) : Option RungRegime :=
  replayRung (h.take k) base

/-- The prefix of length `k` reaches a regime carrying a demand. -/
def DemandAt (S : Stake) (base : RungRegime) (h : List RungEvent) (k : Nat) : Prop :=
  ∃ r, stateAt h base k = some r ∧ HasDemand S r

/-- Two prefix readings are related when both reach regimes some `Iso` relates, or both
reach none. -/
def Related : Option RungRegime → Option RungRegime → Prop
  | some r, some s => Nonempty (Iso r s)
  | none, none => True
  | _, _ => False

/-- Two histories, each from its own base, are class-matched when their prefixes are
related at every count. -/
def Matched (base : RungRegime) (h : List RungEvent) (base' : RungRegime)
    (h' : List RungEvent) : Prop :=
  ∀ k, Related (stateAt h base k) (stateAt h' base' k)

/-- Relatedness is symmetric, through the inverse isomorphism. -/
theorem related_symm {a b : Option RungRegime} (hab : Related a b) : Related b a := by
  cases a with
  | none =>
    cases b with
    | none => trivial
    | some s => exact False.elim hab
  | some r =>
    cases b with
    | none => exact False.elim hab
    | some s =>
      obtain ⟨σ⟩ := hab
      exact ⟨σ.symm⟩

/-- Class-matching is symmetric. -/
theorem matched_symm {base base' : RungRegime} {h h' : List RungEvent}
    (hm : Matched base h base' h') : Matched base' h' base h :=
  fun k => related_symm (hm k)

/-- A regime with ordered requirement pairs is related to itself. -/
theorem related_of_sorted {r : RungRegime} (hr : ∀ q ∈ r.reqs, q.1 ≤ q.2) :
    Related (some r) (some r) :=
  ⟨Iso.refl r hr⟩

/-- Every history from a base with ordered requirement pairs (so from every well-formed
base, by `wf_reqs_sorted`) is class-matched with itself. -/
theorem matched_refl {base : RungRegime} (hb : ∀ q ∈ base.reqs, q.1 ≤ q.2)
    (h : List RungEvent) : Matched base h base h := by
  intro k
  cases hs : stateAt h base k with
  | none => trivial
  | some r =>
    exact related_of_sorted (replay_invariant (fun x => ∀ q ∈ x.reqs, q.1 ≤ q.2)
      (fun _ _ _ hx hstep => reqs_sorted_step hx hstep) (h.take k) base r hb hs)

/-- Negative fixture for `matched_refl`: from `reversedReq`, whose requirement is out of
order, the empty history is not class-matched with itself. -/
theorem matched_refl_needs_sorted_reqs : ¬ Matched reversedReq [] reversedReq [] :=
  fun hm => refl_needs_sorted_reqs (hm 0)

/-- Under a uniform stake, a demand at count `k` of one history gives a demand at count
`k` of any class-matched history. -/
theorem demandAt_fwd {S : Stake} (hu : Uniform S) {base base' : RungRegime}
    {h h' : List RungEvent} (hm : Matched base h base' h') {k : Nat}
    (hd : DemandAt S base h k) : DemandAt S base' h' k := by
  obtain ⟨r, hr, hdem⟩ := hd
  have hk := hm k
  rw [hr] at hk
  cases hs : stateAt h' base' k with
  | none => rw [hs] at hk; exact False.elim hk
  | some s =>
    rw [hs] at hk
    obtain ⟨σ⟩ := hk
    exact ⟨s, hs, (hasDemand_iso_of_uniform hu σ).mp hdem⟩

/-- Under a uniform stake, class-matched histories carry a demand at the same counts. -/
theorem demandAt_matched {S : Stake} (hu : Uniform S) {base base' : RungRegime}
    {h h' : List RungEvent} (hm : Matched base h base' h') (k : Nat) :
    DemandAt S base h k ↔ DemandAt S base' h' k :=
  ⟨demandAt_fwd hu hm, demandAt_fwd hu (matched_symm hm)⟩

/-- Under a uniform stake, two class-matched histories, from any two bases, have the same
first counts in the sense of `WdpBatch10.IsFirstDemandIndex`. No hypothesis on the bases
or on the events. `first_count_needs_uniform` is a pair of class-matched histories and a
non-uniform stake where the equivalence fails at `n = 6`, `k = 5`. -/
theorem first_demand_matched_of_uniform {S : Stake} (hu : Uniform S)
    {base base' : RungRegime} {h h' : List RungEvent} (hm : Matched base h base' h')
    (n k : Nat) :
    IsFirstDemandIndex (DemandAt S base h) n k ↔
      IsFirstDemandIndex (DemandAt S base' h') n k := by
  have fwd : ∀ {b b' : RungRegime} {l l' : List RungEvent}, Matched b l b' l' →
      IsFirstDemandIndex (DemandAt S b l) n k → IsFirstDemandIndex (DemandAt S b' l') n k := by
    intro b b' l l' hbl hf
    exact ⟨hf.1, (demandAt_matched hu hbl k).mp hf.2.1,
      fun j hj hd => hf.2.2 j hj ((demandAt_matched hu hbl j).mpr hd)⟩
  exact ⟨fwd hm, fwd (matched_symm hm)⟩

/-- Under a uniform stake, a first count of one history and a first count of a
class-matched history are equal, whatever bounds they were stated with. Uses
`WdpBatch10.first_demand_unique`. `first_count_needs_uniform` is a pair of class-matched
histories with first counts `6` and `5` under a non-uniform stake. -/
theorem matched_first_counts_equal {S : Stake} (hu : Uniform S)
    {base base' : RungRegime} {h h' : List RungEvent} (hm : Matched base h base' h')
    {n n' k k' : Nat} (h1 : IsFirstDemandIndex (DemandAt S base h) n k)
    (h2 : IsFirstDemandIndex (DemandAt S base' h') n' k') : k = k' := by
  have h1' : IsFirstDemandIndex (DemandAt S base' h') (max n n') k :=
    (first_demand_matched_of_uniform hu hm (max n n') k).mp
      ⟨Nat.le_trans h1.1 (Nat.le_max_left n n'), h1.2⟩
  have h2' : IsFirstDemandIndex (DemandAt S base' h') (max n n') k' :=
    ⟨Nat.le_trans h2.1 (Nat.le_max_right n n'), h2.2⟩
  exact first_demand_unique h1' h2'

/-- `isoHistoryA` and `isoHistoryB` of WdpBatch10 are two different histories from
`genesisRegime` that are class-matched: equal well-formed regimes at counts `0` to `4`,
then `swapA` and `swapB`, related by `swapIso`. -/
theorem swap_histories_matched :
    Matched genesisRegime isoHistoryA genesisRegime isoHistoryB ∧
    isoHistoryA ≠ isoHistoryB := by
  refine ⟨?_, by decide⟩
  intro k
  cases k with
  | zero => exact related_of_sorted (r := ⟨0, [], [], [], []⟩) (by decide)
  | succ k =>
  cases k with
  | zero => exact related_of_sorted (r := ⟨1, [], [], [], []⟩) (by decide)
  | succ k =>
  cases k with
  | zero => exact related_of_sorted (r := ⟨2, [], [], [], []⟩) (by decide)
  | succ k =>
  cases k with
  | zero => exact related_of_sorted (r := ⟨3, [], [], [], []⟩) (by decide)
  | succ k =>
  cases k with
  | zero => exact related_of_sorted (r := ⟨3, [1], [], [], []⟩) (by decide)
  | succ n =>
    have ha : isoHistoryA.take (n + 5) = isoHistoryA :=
      List.take_of_length_le (Nat.le_add_left 5 n)
    have hb : isoHistoryB.take (n + 5) = isoHistoryB :=
      List.take_of_length_le (Nat.le_add_left 5 n)
    show Related (replayRung (isoHistoryA.take (n + 5)) genesisRegime)
      (replayRung (isoHistoryB.take (n + 5)) genesisRegime)
    rw [ha, hb]
    exact (show Related (some swapA) (some swapB) from ⟨swapIso⟩)

/-- Under the all-apart stake, `2` is a first count of `isoHistoryA` from `genesisRegime`
(two data and no form at count `2`; at most one datum before), and so, by
`first_demand_matched_of_uniform`, of the class-matched `isoHistoryB`. -/
theorem swap_histories_first_count :
    IsFirstDemandIndex (DemandAt allApartStake genesisRegime isoHistoryA) 5 2 ∧
    IsFirstDemandIndex (DemandAt allApartStake genesisRegime isoHistoryB) 5 2 := by
  have hA : IsFirstDemandIndex (DemandAt allApartStake genesisRegime isoHistoryA) 5 2 := by
    refine ⟨by decide, ⟨⟨2, [], [], [], []⟩, rfl, 0, 1, by decide, by decide, ?_⟩, ?_⟩
    · intro ⟨c, hc, _⟩
      exact absurd hc.1 (Nat.not_lt_zero _)
    · intro j hj ⟨r, hr, hd⟩
      have hdata : r.data ≤ 1 := by
        cases j with
        | zero =>
          have e : (⟨0, [], [], [], []⟩ : RungRegime) = r := Option.some.inj hr
          rw [← e]; decide
        | succ j =>
          cases j with
          | zero =>
            have e : (⟨1, [], [], [], []⟩ : RungRegime) = r := Option.some.inj hr
            rw [← e]; decide
          | succ j => omega
      exact no_demand_below_two allApartStake hdata hd
  exact ⟨hA,
    (first_demand_matched_of_uniform uniform_inhabited.2 swap_histories_matched.1 5 2).mp hA⟩

/-- The pair `(1, 2)` is to be read alike; every other pair is free. Not uniform. -/
def same12Stake : Stake := fun i j => if i = 1 ∧ j = 2 then .same else .free

/-- `isoHistoryA` of WdpBatch10 followed by a second instance, on datum `2`. -/
def lateHistoryA : List RungEvent :=
  [.admitDatum, .admitDatum, .admitDatum, .admitForm 1, .admitInst 0 [0], .admitInst 0 [2]]

/-- `isoHistoryB` of WdpBatch10 followed by a second instance, on datum `0`. -/
def lateHistoryB : List RungEvent :=
  [.admitDatum, .admitDatum, .admitDatum, .admitForm 1, .admitInst 0 [2], .admitInst 0 [0]]

/-- The regime `lateHistoryA` reaches: `swapA` with a second instance, on datum `2`. -/
def lateA : RungRegime := ⟨3, [1], [(0, [0]), (0, [2])], [], []⟩
/-- The regime `lateHistoryB` reaches: `swapB` with a second instance, on datum `0`. -/
def lateB : RungRegime := ⟨3, [1], [(0, [2]), (0, [0])], [], []⟩

/-- `lateA` and `lateB` are related by exchanging the data `0` and `2`. -/
def lateIso : Iso lateA lateB :=
  ⟨swap02, swap02, id, id, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

/-- Negative fixture for `Uniform` in `first_demand_matched_of_uniform` and
`matched_first_counts_equal`. `lateHistoryA` and `lateHistoryB` are class-matched from
`genesisRegime`: equal regimes at counts `0` to `4`, then `swapA` and `swapB`, then `lateA`
and `lateB`. Under the non-uniform `same12Stake` a demand needs the data `1` and `2` to be
read differently. The second history reaches that at count `5` (instance on datum `2`), the
first only at count `6`. So both histories have a first count and the two differ, in the
context reading and in WdpBatch10's computed first index. With
`matched_first_counts_equal` this also states that the stake is not uniform. -/
theorem first_count_needs_uniform :
    Matched genesisRegime lateHistoryA genesisRegime lateHistoryB ∧
    IsFirstDemandIndex (DemandAt same12Stake genesisRegime lateHistoryA) 6 6 ∧
    IsFirstDemandIndex (DemandAt same12Stake genesisRegime lateHistoryB) 6 5 ∧
    firstDemandIndexOpt same12Stake genesisRegime lateHistoryA = some 6 ∧
    firstDemandIndexOpt same12Stake genesisRegime lateHistoryB = some 5 ∧
    ¬ Uniform same12Stake := by
  have hm : Matched genesisRegime lateHistoryA genesisRegime lateHistoryB := by
    intro k
    cases k with
    | zero => exact related_of_sorted (r := ⟨0, [], [], [], []⟩) (by decide)
    | succ k =>
    cases k with
    | zero => exact related_of_sorted (r := ⟨1, [], [], [], []⟩) (by decide)
    | succ k =>
    cases k with
    | zero => exact related_of_sorted (r := ⟨2, [], [], [], []⟩) (by decide)
    | succ k =>
    cases k with
    | zero => exact related_of_sorted (r := ⟨3, [], [], [], []⟩) (by decide)
    | succ k =>
    cases k with
    | zero => exact related_of_sorted (r := ⟨3, [1], [], [], []⟩) (by decide)
    | succ k =>
    cases k with
    | zero => exact (show Related (some swapA) (some swapB) from ⟨swapIso⟩)
    | succ n =>
      have ha : lateHistoryA.take (n + 6) = lateHistoryA :=
        List.take_of_length_le (Nat.le_add_left 6 n)
      have hb : lateHistoryB.take (n + 6) = lateHistoryB :=
        List.take_of_length_le (Nat.le_add_left 6 n)
      show Related (replayRung (lateHistoryA.take (n + 6)) genesisRegime)
        (replayRung (lateHistoryB.take (n + 6)) genesisRegime)
      rw [ha, hb]
      exact (show Related (some lateA) (some lateB) from ⟨lateIso⟩)
  have key : ∀ {r : RungRegime}, HasDemand same12Stake r →
      2 < r.data ∧ ¬ collapsed r 1 2 := by
    intro r ⟨i, j, hd⟩
    cases Decidable.em (i = 1 ∧ j = 2) with
    | inl h =>
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hd.2.1, hd.2.2⟩
    | inr h =>
      have hfree : same12Stake i j = StakeLabel.free := if_neg h
      exact absurd hfree (demand_label_ne_free hd)
  have early : ∀ h : List RungEvent,
      (∀ k, k < 5 → (stateAt h genesisRegime k).map (fun r => r.insts) = some []) →
      ∀ j, j < 5 → ¬ DemandAt same12Stake genesisRegime h j := by
    intro h tab j hj ⟨r, hr, hd⟩
    have t := tab j hj
    rw [hr] at t
    have hins : r.insts = [] := Option.some.inj t
    obtain ⟨h2, hnc⟩ := key hd
    apply hnc
    intro c hc
    exact exhausted_of_no_inst (f := c.form) (fun p hp => by rw [hins] at hp; cases hp)
      c hc rfl 1 2 (Nat.lt_trans (by decide) h2) h2
  have noA5 : ¬ HasDemand same12Stake swapA := by
    intro hd
    apply (key hd).2
    intro c hc
    have hc0 := ctx_of_single_unary rfl hc
    subst hc0
    decide
  have hA : IsFirstDemandIndex (DemandAt same12Stake genesisRegime lateHistoryA) 6 6 := by
    refine ⟨Nat.le_refl 6, ⟨lateA, rfl, 1, 2, by decide, by decide, ?_⟩, ?_⟩
    · show ¬ collapsed lateA 1 2
      intro hcol
      exact absurd (hcol ⟨0, [none]⟩ (by decide)) (by decide)
    · intro j hj hd
      cases Decidable.em (j < 5) with
      | inl h5 => exact early lateHistoryA (by decide) j h5 hd
      | inr h5 =>
        have e5 : j = 5 := by omega
        subst e5
        obtain ⟨r, hr, hdem⟩ := hd
        have e : swapA = r := Option.some.inj hr
        rw [← e] at hdem
        exact noA5 hdem
  have hB : IsFirstDemandIndex (DemandAt same12Stake genesisRegime lateHistoryB) 6 5 := by
    refine ⟨by decide, ⟨swapB, rfl, 1, 2, by decide, by decide, ?_⟩,
      early lateHistoryB (by decide)⟩
    show ¬ collapsed swapB 1 2
    intro hcol
    exact absurd (hcol ⟨0, [none]⟩ (by decide)) (by decide)
  exact ⟨hm, hA, hB, by decide, by decide,
    fun hu => absurd (matched_first_counts_equal hu hm hA hB) (by decide)⟩

/-- Rename the token of every supply by `g`; every other event is kept. -/
def renameSupply (g : Nat → Nat) : RungEvent → RungEvent
  | .supply t => .supply (g t)
  | e => e

/-- A history with its supply tokens renamed replays to what the history replays to, from
every base. `WdpBatch9.replay_supplies_no_op` covers all-supply histories only. -/
theorem replay_renameSupply (g : Nat → Nat) :
    ∀ (h : List RungEvent) (base : RungRegime),
      replayRung (h.map (renameSupply g)) base = replayRung h base := by
  intro h
  induction h with
  | nil => intro base; rfl
  | cons e rest ih =>
    intro base
    have hstep : stepRung base (renameSupply g e) = stepRung base e := by
      cases e <;> rfl
    show (renameSupply g e :: rest.map (renameSupply g)).foldlM stepRung base =
      (e :: rest).foldlM stepRung base
    simp only [List.foldlM_cons, hstep]
    cases stepRung base e with
    | none => rfl
    | some r => exact ih r

/-- Every prefix of the renamed history reaches what the same prefix of the history
reaches. -/
theorem stateAt_renameSupply (g : Nat → Nat) (h : List RungEvent) (base : RungRegime)
    (k : Nat) : stateAt (h.map (renameSupply g)) base k = stateAt h base k := by
  unfold stateAt
  rw [← List.map_take]
  exact replay_renameSupply g (h.take k) base

/-- Renaming the token every supply of a history carries moves no first count, under any
stake. -/
theorem first_demand_renameSupply (S : Stake) (g : Nat → Nat) (base : RungRegime)
    (h : List RungEvent) (n k : Nat) :
    IsFirstDemandIndex (DemandAt S base (h.map (renameSupply g))) n k ↔
      IsFirstDemandIndex (DemandAt S base h) n k := by
  unfold IsFirstDemandIndex DemandAt
  simp only [stateAt_renameSupply]

/-- Renaming supply tokens does not change WdpBatch10's computed first index. -/
theorem firstDemandIndexOpt_renameSupply (stake : Stake) (g : Nat → Nat)
    (base : RungRegime) (h : List RungEvent) :
    firstDemandIndexOpt stake base (h.map (renameSupply g)) =
      firstDemandIndexOpt stake base h := by
  unfold firstDemandIndexOpt
  simp only [List.length_map, ← List.map_take, replay_renameSupply]

/-- Fixture: changing a supply token leaves the replay as it was; changing the arity an
`admitForm` carries does not. -/
theorem only_supply_tokens_inert :
    replayRung [.supply 0, .admitDatum, .admitForm 1] genesisRegime =
      replayRung [.supply 7, .admitDatum, .admitForm 1] genesisRegime ∧
    replayRung [.supply 0, .admitDatum, .admitForm 1] genesisRegime ≠
      replayRung [.supply 0, .admitDatum, .admitForm 2] genesisRegime := by
  decide

end WitnessedDifference.RungIso
