import Aleph.«1.2.0.0.12.Regime4Renaming»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/Regime4Uncollapse.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Uncollapse by mention, re-collapse, families and the genesis floor on `Regime4`

Core-only restatement, on a different carrier, of results of the legacy repository 19L57G1 at
revision 217130a61a1c591d42f746f7508ffa27b6f7b03b:
`research/uncollapse/lean/ResearchUncollapse.lean` (`uncollapse_only_by_mention`,
`uncollapse_only_by_mention_delta`, `mention_not_sufficient`, `recollapse_by_instance`,
`recollapse_breaks_requirement`, `recollapse_not_validResponse`, `separable_unadmitted`,
`uncollapse_family_sep_iff`, `family_index_dependence`, `collapsedInR_rename_cons`) and
`textbook/institutions/units/16_uncollapse_and_recollapse.md`.

Layer: formal distinction. The statements are about collapse and separability of the 4-tuple
`MinimalSeparation.Regime4` under admitted items (`applyItem4`, `applyDelta4`) and under adding a
regime to a family. The genesis floor is a lower bound for one stated task. Nothing here is an
operational specification or a performed witnessing.

Carrier. The legacy uses the sealed 6-tuple `Regime` with a single-item `applyItem` and a
well-formedness predicate. Omega's `Regime4` has `data`, `forms`, `insts`, `reqs`, no rule store
and no well-formedness predicate. This is a restatement, not a port: the mention criterion is
derived again on `Regime4`, with its own proofs.

Admissions, each named where it is used:
* `Wf4`, a local well-formedness predicate (every admitted instance names a declared form and uses
  only admitted data). It is a hypothesis of `wf4_applyItem4`, `wf4_applyDelta4`,
  `uncollapse_item_only_by_mention`, `uncollapse_delta_only_by_mention`,
  `uncollapse_item_only_by_new_mention`, `uncollapse_item_iff_new_mention`; `collapsed4_newDatum` and `collapsed4_unadmitted_pair` take
  only its range clause as their hypothesis. Its two clauses are each shown necessary by a decided fixture
  (`wf_range_clause_needed`, `wf_form_clause_needed`). `Wf4` does not demand that instance arities
  match their forms; no statement needs it.
* Raw natural-number indices for data, forms and the pair `d, d'`: `separable4` and `collapsed4`
  range over bare naturals (audit: `separable4_unadmitted_audit`).
* Family comparison by identical raw indices (`collapsedIn4`) and, for the repaired family, a
  supplied index map per member (`collapsedInR4`), with `Ren4` renamings from `Regime4Renaming`.
* `DecidableEq` on `Nat`, `List Nat` and `Regime4` (derived or core), used by `decide` fixtures.
* Choice of fixtures (small regimes `rangeBad`, `formBad`, `bothMarked`, `unmarked`, `markA`).

Lower bound. Theorem `genesis_floor_two_items`. Task: separate a pair `i, j` by an admitted delta
starting from a regime with no declared form and no admitted instance, for any data count and any
requirements. Comparison class: every list of `Item4` for which `applyDelta4` succeeds and whose
result separates the pair, of any length and any content. Cost measure: the number of items. The bound is 2 and it is attained
(`genesis_two_items_attained`, on `R2L4` with `newForm 1, newInst 0 [0]`). Relation to DER-07
(`MinimalSeparation.cost1_insufficient_general`, `mu2_unique_general`): DER-07 excludes length one
for the fixed regime `R2L4` and the pair `(0, 1)` and gives uniqueness of two-item responses under
arity weights; here the bound is for every genesis regime, every pair and every length, and no
weight or uniqueness claim is made. The cost is an item count, not an arity-weighted cost.

Relation to TFQ-0631. `PrimitiveContextFloor.one_instance_separates_iff_touches` states, on its
own carrier of tuples over a decidable type and without forms, that one instance separates a
distinct pair exactly when the tuple touches it. `one_instance_separates_iff_mentions` is the
matching statement on `Regime4` after one `newInst` from a regime with no instances; it is derived
from the exact criterion below, and this module does not import `PrimitiveContextFloor`.

Negative fixtures and the hypothesis each shows to be needed:
* `wf_range_clause_needed`: without the argument-range clause of `Wf4`, a fresh datum (not an
  instance) uncollapses a pair.
* `wf_form_clause_needed`: without the form-range clause, a new form uncollapses a pair.
* `mention_not_sufficient`, `delta_mentions_not_sufficient`: mention alone is not enough for one
  item (the instance must be new), and the criterion does not lift to deltas (two mentioning
  instances each uncollapse, the delta that admits both does not).
* `iff_needs_distinct_pair`: the exact criterion needs `d ≠ d'`.
* `genesis_floor_needs_no_form`, `genesis_floor_needs_no_instance`: the floor needs both
  genesis clauses.
* `family_index_dependence`: raw-index families depend on presentation.

Differences from the legacy statements:
* Restated on `Regime4`. The necessity of mention (`uncollapse_item_only_by_mention`,
  `uncollapse_delta_only_by_mention`) is derived afresh. Its `newDatum` case uses the argument
  clause of `Wf4` and its `newForm` case reuses `collapsed4_fresh_form_iff`.
* Strengthened: on `Regime4` the necessity becomes an exact criterion for one item
  (`uncollapse_item_iff_new_mention`): a collapsed pair `d ≠ d'` is uncollapsed by an admitted item
  iff the item is an instance new to the regime that mentions `d` or `d'`. The legacy only had
  necessity; its sufficiency failure came from rules, which `Regime4` lacks. The replacement
  fixture is re-admission of a present instance.
* Not carried: the rule re-collapse (`recollapse_by_rule`, `recollapse_not_validResponse` for a rule)
  and `collapsed_ruleAll`, because `Regime4` has no rules. The Apartness section of the legacy
  (`separable_isApart`, `collapsedIn_iff_indist`) is not carried either, nor `uncollapse_by_delta`
  as a separate result (its single-item uncollapse is the second conjunct of
  `delta_mentions_not_sufficient`).
* The validity facts are generalised: any delta whose result collapses an imposed requirement
  (`not_validResponse4_of_collapsed_req`) or its own target
  (`not_validResponse4_of_collapsed_target`) is not a valid response; the legacy fixtures are
  instances (`recollapse_breaks_requirement`, `recollapse_not_validResponse4`).
* The unadmitted-index audit is carried as a fixture and extended by
  `collapsed4_unadmitted_pair`: given the range clause of `Wf4`, any two unadmitted data are collapsed.
* The legacy `uncollapse_family_sep_iff` is carried as `family_uncollapse_iff_separates` on a list
  of `Regime4`; its hypothesis that the old family collapses the pair is used. The legacy
  `separable_of_not_collapsed` is replaced by `Regime4Renaming.separable4_iff_not_collapsed4`.
* `family_index_dependence` uses the renaming `swapRen01 : Ren4 3` of `Regime4Renaming`
  (`mapData4`) in place of the legacy `renameRegime`.

Not carried from unit 16 of the textbook: `recollapse_changes_views`, `verdict_mono` (RegimeBridge)
and `collapsed_iff_indist`.

OPEN or OWED: the 6-tuple statements with rules; the Apartness packaging; extension of the exact
criterion from one item to a delta (the delta statement is only a necessity, and
`delta_mentions_not_sufficient` shows the iff fails there); an arity-weighted genesis floor beyond
DER-07; any statement on a regime outside `Wf4`.
-/

namespace WitnessedDifference.Regime4Uncollapse

open OmegaCodex.MinimalSeparation
open OmegaCodex.Regime4Renaming

/-! ## 1. The local well-formedness admission and basic helpers -/

/-- Local well-formedness admission for `Regime4` (the carrier has none of its own): every admitted
instance names an existing form and only admitted data. Arities are not demanded. -/
def Wf4 (r : Regime4) : Prop :=
  (∀ p ∈ r.insts, p.1 < r.forms.length) ∧ (∀ p ∈ r.insts, ∀ x ∈ p.2, x < r.data)

instance (r : Regime4) : Decidable (Wf4 r) := by
  unfold Wf4
  infer_instance

theorem collapsed4_self (r : Regime4) (d : Nat) : collapsed4 r d d :=
  fun _ _ => Iff.rfl

theorem applyDelta4_nil (r : Regime4) : applyDelta4 r [] = some r := rfl

theorem applyDelta4_cons (r : Regime4) (it : Item4) (rest : List Item4) :
    applyDelta4 r (it :: rest) = (applyItem4 r it).bind (fun t => applyDelta4 t rest) := by
  unfold applyDelta4
  cases h : applyItem4 r it with
  | none => simp [List.foldlM, h]
  | some t => simp [List.foldlM, h]

/-- A well-formed context has a hole, so the plugged datum occurs among the plugged arguments. -/
theorem mem_plug4_args {c : Ctx4} (hn : none ∈ c.slots) (d : Nat) : d ∈ (plug4 c d).2 :=
  List.mem_map.mpr ⟨none, hn, rfl⟩

/-- The hole of a context reads the plugged datum back: equal plugs give equal data. -/
theorem hole_reflects4 {d d' : Nat} :
    ∀ (slots : List (Option Nat)), none ∈ slots →
      slots.map (fun s => s.getD d) = slots.map (fun s => s.getD d') → d = d'
  | [], hn, _ => nomatch hn
  | none :: _, _, h => (List.cons.inj h).1
  | some _ :: rest, hn, h =>
      hole_reflects4 rest
        (match hn with
          | .tail _ h' => h')
        (List.cons.inj h).2

theorem plug4_inj_datum {c : Ctx4} (hn : none ∈ c.slots) {d d' : Nat}
    (h : plug4 c d = plug4 c d') : d = d' :=
  hole_reflects4 c.slots hn (congrArg Prod.snd h)

/-- A derivable plug forces every filled slot of a well-formed regime into the admitted range. -/
theorem slotsOk_of_derivable {r : Regime4} (hr : ∀ p ∈ r.insts, ∀ x ∈ p.2, x < r.data) {c : Ctx4} {d : Nat}
    (hd : derivable4 r (plug4 c d)) : ∀ s ∈ c.slots, slotOk4 r.data s := by
  intro s hs
  cases s with
  | none => trivial
  | some x =>
      have hx : x ∈ (plug4 c d).2 := List.mem_map.mpr ⟨some x, hs, rfl⟩
      exact hr _ hd x hx

theorem applyItem4_newDatum_eq {r s : Regime4} (h : applyItem4 r .newDatum = some s) :
    s = { r with data := r.data + 1 } :=
  (Option.some.inj h).symm

theorem applyItem4_newForm_eq {r s : Regime4} {a : Nat} (h : applyItem4 r (.newForm a) = some s) :
    1 ≤ a ∧ s = { r with forms := r.forms ++ [a] } := by
  simp only [applyItem4] at h
  split at h
  · next hg => exact ⟨hg, (Option.some.inj h).symm⟩
  · cases h

theorem applyItem4_newInst_eq {r s : Regime4} {f : Nat} {args : List Nat}
    (h : applyItem4 r (.newInst f args) = some s) :
    (f < r.forms.length ∧ args.length = r.forms.getD f 0 ∧ ∀ x ∈ args, x < r.data) ∧
      s = { r with insts := insertNew4 r.insts (f, args) } := by
  simp only [applyItem4] at h
  split at h
  · next hg => exact ⟨hg, (Option.some.inj h).symm⟩
  · cases h

theorem wf4_applyItem4 {r s : Regime4} {it : Item4} (hwf : Wf4 r)
    (h : applyItem4 r it = some s) : Wf4 s := by
  cases it with
  | newDatum =>
      obtain rfl := applyItem4_newDatum_eq h
      exact ⟨fun p hp => hwf.1 p hp, fun p hp x hx => Nat.lt_succ_of_lt (hwf.2 p hp x hx)⟩
  | newForm a =>
      obtain rfl := (applyItem4_newForm_eq h).2
      refine ⟨fun p hp => ?_, fun p hp x hx => hwf.2 p hp x hx⟩
      have := hwf.1 p hp
      change p.1 < (r.forms ++ [a]).length
      rw [List.length_append]
      omega
  | newInst f args =>
      obtain ⟨hg, hs⟩ := applyItem4_newInst_eq h
      subst hs
      refine ⟨fun p hp => ?_, fun p hp x hx => ?_⟩
      · rcases (mem_insertNew4_iff r.insts (f, args) p).mp hp with hp | hp
        · exact hwf.1 p hp
        · subst hp; exact hg.1
      · rcases (mem_insertNew4_iff r.insts (f, args) p).mp hp with hp | hp
        · exact hwf.2 p hp x hx
        · subst hp; exact hg.2.2 x hx

theorem wf4_applyDelta4 :
    ∀ (δ : List Item4) {r s : Regime4}, Wf4 r → applyDelta4 r δ = some s → Wf4 s
  | [], r, s, hwf, h => by
      have hs : s = r := (Option.some.inj h).symm
      subst hs; exact hwf
  | it :: rest, r, s, hwf, h => by
      rw [applyDelta4_cons] at h
      cases ha : applyItem4 r it with
      | none => rw [ha] at h; cases h
      | some t =>
          rw [ha] at h
          exact wf4_applyDelta4 rest (wf4_applyItem4 hwf ha) h

/-! ## 2. Mention is necessary for uncollapse -/

/-- A fresh datum keeps a collapsed pair collapsed, given only the range clause of `Wf4` (taken as
the hypothesis `hr`; the form clause is not read): a context that
uses the new datum plugs to an instance that cannot be derivable. The converse direction is
`collapsed4_fresh_datum_imp`. -/
theorem collapsed4_newDatum {r : Regime4} (hr : ∀ p ∈ r.insts, ∀ x ∈ p.2, x < r.data)
    {d d' : Nat} (h : collapsed4 r d d') :
    collapsed4 { r with data := r.data + 1 } d d' := by
  intro c hc
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · have hall := slotsOk_of_derivable hr (r := r) hd
    exact (h c ⟨hc.1, hc.2.1, hc.2.2.1, hall⟩).mp hd
  · have hall := slotsOk_of_derivable hr (r := r) hd
    exact (h c ⟨hc.1, hc.2.1, hc.2.2.1, hall⟩).mpr hd

/-- An admitted instance whose arguments mention neither datum keeps a collapsed pair collapsed.
No well-formedness is needed: the hole of every context puts the plugged datum into the tuple. -/
theorem collapsed4_newInst_unmentioned {r : Regime4} {f : Nat} {args : List Nat} {d d' : Nat}
    (hd : d ∉ args) (hd' : d' ∉ args) (h : collapsed4 r d d') :
    collapsed4 { r with insts := insertNew4 r.insts (f, args) } d d' := by
  intro c hc
  have hn : none ∈ c.slots := hc.2.2.1
  have e : ∀ x, x ∉ args → plug4 c x ≠ (f, args) := by
    intro x hx he
    exact hx (by have := mem_plug4_args hn x; rw [he] at this; exact this)
  show plug4 c d ∈ insertNew4 r.insts (f, args) ↔ plug4 c d' ∈ insertNew4 r.insts (f, args)
  rw [mem_insertNew4_iff, mem_insertNew4_iff]
  exact or_congr (h c hc) (iff_of_false (e d hd) (e d' hd'))

/-- Necessity of mention for one admitted item (the form that needs no equality hypothesis): on a
well-formed regime, an item that is not an instance mentioning `d` or `d'` keeps the pair
collapsed. -/
theorem uncollapse_item_only_by_mention {r s : Regime4} {it : Item4} {d d' : Nat} (hwf : Wf4 r)
    (hs : applyItem4 r it = some s) (h : collapsed4 r d d')
    (hno : ¬ ∃ f args, it = .newInst f args ∧ (d ∈ args ∨ d' ∈ args)) : collapsed4 s d d' := by
  cases it with
  | newDatum =>
      obtain rfl := applyItem4_newDatum_eq hs
      exact collapsed4_newDatum hwf.2 h
  | newForm a =>
      obtain rfl := (applyItem4_newForm_eq hs).2
      exact (collapsed4_fresh_form_iff r a d d' hwf.1).mpr h
  | newInst f args =>
      obtain ⟨_, rfl⟩ := applyItem4_newInst_eq hs
      exact collapsed4_newInst_unmentioned
        (fun m => hno ⟨f, args, rfl, Or.inl m⟩) (fun m => hno ⟨f, args, rfl, Or.inr m⟩) h

/-- The same for a whole delta: if no item is an instance mentioning `d` or `d'`, the collapse of
`d, d'` survives the delta. -/
theorem uncollapse_delta_only_by_mention {d d' : Nat} :
    ∀ (δ : List Item4) {r s : Regime4}, Wf4 r → applyDelta4 r δ = some s → collapsed4 r d d' →
      (∀ it ∈ δ, ¬ ∃ f args, it = .newInst f args ∧ (d ∈ args ∨ d' ∈ args)) →
      collapsed4 s d d'
  | [], r, s, _, h, hc, _ => by
      obtain rfl : s = r := (Option.some.inj h).symm
      exact hc
  | it :: rest, r, s, hwf, h, hc, hno => by
      rw [applyDelta4_cons] at h
      cases ha : applyItem4 r it with
      | none => rw [ha] at h; cases h
      | some t =>
          rw [ha] at h
          exact uncollapse_delta_only_by_mention rest (wf4_applyItem4 hwf ha) h
            (uncollapse_item_only_by_mention hwf ha hc (hno it (List.mem_cons_self ..)))
            (fun it' hm => hno it' (List.mem_cons_of_mem _ hm))

/-- Necessity with the newness clause: an item that uncollapses a collapsed pair is an instance
that is new to the regime and mentions `d` or `d'`. -/
theorem uncollapse_item_only_by_new_mention {r s : Regime4} {it : Item4} {d d' : Nat}
    (hwf : Wf4 r) (hs : applyItem4 r it = some s) (h : collapsed4 r d d')
    (hnc : ¬ collapsed4 s d d') :
    ∃ f args, it = .newInst f args ∧ (f, args) ∉ r.insts ∧ (d ∈ args ∨ d' ∈ args) := by
  cases it with
  | newDatum =>
      exact absurd (uncollapse_item_only_by_mention hwf hs h
        (fun ⟨_, _, he, _⟩ => nomatch he)) hnc
  | newForm a =>
      exact absurd (uncollapse_item_only_by_mention hwf hs h
        (fun ⟨_, _, he, _⟩ => nomatch he)) hnc
  | newInst f args =>
      by_cases hm : (f, args) ∈ r.insts
      · obtain ⟨_, rfl⟩ := applyItem4_newInst_eq hs
        have e : insertNew4 r.insts (f, args) = r.insts := by
          unfold insertNew4; rw [if_pos hm]
        rw [e] at hnc
        exact absurd h hnc
      · by_cases hmen : d ∈ args ∨ d' ∈ args
        · exact ⟨f, args, rfl, hm, hmen⟩
        · exact absurd (uncollapse_item_only_by_mention hwf hs h
            (fun ⟨_, _, he, hm'⟩ => by
              injection he with _ ha
              subst ha
              exact hmen hm')) hnc

/-! ## 3. A new mentioning instance does uncollapse: the exact criterion for one item -/

/-- The context that puts a hole at every occurrence of `d` in `args`. -/
def holeAt4 (d : Nat) (args : List Nat) : List (Option Nat) :=
  args.map (fun x => if x = d then none else some x)

theorem holeAt4_plug (d : Nat) :
    ∀ args : List Nat, (holeAt4 d args).map (fun s => s.getD d) = args
  | [] => rfl
  | x :: rest => by
      have ih := holeAt4_plug d rest
      have hx : (if x = d then (none : Option Nat) else some x).getD d = x := by
        by_cases h : x = d
        · rw [if_pos h]; exact h.symm
        · rw [if_neg h]; rfl
      show (if x = d then (none : Option Nat) else some x).getD d ::
        (holeAt4 d rest).map (fun s => s.getD d) = x :: rest
      rw [hx, ih]

theorem holeAt4_has_hole {d : Nat} {args : List Nat} (hd : d ∈ args) : none ∈ holeAt4 d args :=
  List.mem_map.mpr ⟨d, hd, by rw [if_pos rfl]⟩

/-- A new instance that mentions `d` separates `d` from any other `d'` that was collapsed with it.
The separating context is the hole-at-`d` context of the new tuple. -/
theorem newInst_mention_separates {r s : Regime4} {f : Nat} {args : List Nat} {d d' : Nat}
    (hs : applyItem4 r (.newInst f args) = some s) (hnew : (f, args) ∉ r.insts)
    (hd : d ∈ args) (hne : d ≠ d') (h : collapsed4 r d d') : separable4 s d d' := by
  obtain ⟨hg, rfl⟩ := applyItem4_newInst_eq hs
  let c : Ctx4 := ⟨f, holeAt4 d args⟩
  have hn : none ∈ c.slots := holeAt4_has_hole hd
  have hwc : wfCtx4 r c := by
    refine ⟨hg.1, ?_, hn, ?_⟩
    · show (holeAt4 d args).length = r.forms.getD f 0
      rw [← hg.2.1]
      exact List.length_map ..
    · intro sl hsl
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hsl
      by_cases hxd : x = d
      · rw [if_pos hxd]; trivial
      · rw [if_neg hxd]; exact hg.2.2 x hx
  have hp : plug4 c d = (f, args) := by
    show (f, (holeAt4 d args).map (fun s => s.getD d)) = (f, args)
    rw [holeAt4_plug]
  refine ⟨c, hwc, fun hiff => ?_⟩
  have hL : derivable4 { r with insts := insertNew4 r.insts (f, args) } (plug4 c d) := by
    show plug4 c d ∈ insertNew4 r.insts (f, args)
    rw [mem_insertNew4_iff]; exact Or.inr hp
  rcases (mem_insertNew4_iff r.insts (f, args) _).mp (hiff.mp hL) with hr | he
  · have : plug4 c d ∈ r.insts := (h c hwc).mpr hr
    rw [hp] at this
    exact hnew this
  · exact hne (plug4_inj_datum hn (hp.trans he.symm))

/-- **Exact criterion for one item.** On a well-formed regime, a collapsed pair `d ≠ d'` is
uncollapsed by an admitted item exactly when the item is an instance that is new to the regime and
mentions `d` or `d'`. -/
theorem uncollapse_item_iff_new_mention {r s : Regime4} {it : Item4} {d d' : Nat} (hwf : Wf4 r)
    (hs : applyItem4 r it = some s) (hne : d ≠ d') (h : collapsed4 r d d') :
    ¬ collapsed4 s d d' ↔
      ∃ f args, it = .newInst f args ∧ (f, args) ∉ r.insts ∧ (d ∈ args ∨ d' ∈ args) := by
  constructor
  · exact uncollapse_item_only_by_new_mention hwf hs h
  · rintro ⟨f, args, rfl, hnew, hmen | hmen⟩
    · exact separable4_not_collapsed4 (newInst_mention_separates hs hnew hmen hne h)
    · exact fun hc => separable4_not_collapsed4
        (separable4_symm (newInst_mention_separates hs hnew hmen (Ne.symm hne) (collapsed4_symm h)))
        hc

/-- Bridge to the no-form one-instance floor (`PrimitiveContextFloor.one_instance_separates_iff_touches`,
TFQ-0631): on a regime with no instances, one admitted instance separates `d ≠ d'` exactly when its
tuple mentions one of them. Here it is the empty-regime case of `uncollapse_item_iff_new_mention`. -/
theorem one_instance_separates_iff_mentions {r s : Regime4} {f : Nat} {args : List Nat}
    {d d' : Nat} (hi : r.insts = []) (hs : applyItem4 r (.newInst f args) = some s)
    (hne : d ≠ d') : separable4 s d d' ↔ d ∈ args ∨ d' ∈ args := by
  have hwf : Wf4 r := by
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩ <;>
    · rw [hi] at hp
      cases hp
  have key := uncollapse_item_iff_new_mention hwf hs hne (collapsed4_of_no_insts r hi d d')
  rw [separable4_iff_not_collapsed4, key]
  constructor
  · rintro ⟨f', args', he, _, hm⟩
    injection he with _ ha
    subst ha
    exact hm
  · intro hm
    refine ⟨f, args, rfl, fun hmem => ?_, hm⟩
    rw [hi] at hmem
    cases hmem

/-! ## 4. Fixtures: the well-formedness admission, mention versus newness, the distinctness clause -/

theorem ctx_unary4 {r : Regime4} (hf : r.forms = [1]) {c : Ctx4} (hc : wfCtx4 r c) :
    c = ⟨0, [none]⟩ := by
  obtain ⟨h1, h2, h3, _⟩ := hc
  rcases c with ⟨form, slots⟩
  rw [hf] at h1 h2
  have h0 : form = 0 := by
    have h1' : form < 1 := h1
    omega
  subst h0
  have hlen : slots.length = 1 := h2
  match slots, hlen with
  | [x], _ =>
      cases h3 with
      | head => rfl
      | tail _ h => nomatch h

theorem ctx_binary4 {r : Regime4} (hf : r.forms = [2]) {c : Ctx4} (hc : wfCtx4 r c) :
    ∃ a b, c = ⟨0, [a, b]⟩ ∧ slotOk4 r.data a ∧ slotOk4 r.data b := by
  obtain ⟨h1, h2, _, h4⟩ := hc
  rcases c with ⟨form, slots⟩
  rw [hf] at h1 h2
  have h0 : form = 0 := by
    have h1' : form < 1 := h1
    omega
  subst h0
  have hlen : slots.length = 2 := h2
  match slots, hlen with
  | [a, b], _ => exact ⟨a, b, rfl, h4 a (List.mem_cons_self ..), h4 b (by simp)⟩

theorem slotOk4_one {a : Option Nat} (h : slotOk4 1 a) : a = none ∨ a = some 0 := by
  cases a with
  | none => exact Or.inl rfl
  | some x =>
      have hx : x < 1 := h
      have h0 : x = 0 := by omega
      exact Or.inr (by rw [h0])

/-- One datum and a binary form whose only instance uses the datum 1 outside the data range. -/
def rangeBad : Regime4 := ⟨1, [2], [(0, [0, 1])], []⟩
/-- A unary form and an instance of a form that is not declared. -/
def formBad : Regime4 := ⟨1, [1], [(1, [0])], []⟩

/-- **The range clause of `Wf4` is needed.** `rangeBad` has its instance forms in range but an
argument outside the data. Its pair `(0, 2)` is collapsed, and admitting a fresh datum, which is
not an instance, separates it: the necessity statement fails without that clause. -/
theorem wf_range_clause_needed :
    (∀ p ∈ rangeBad.insts, p.1 < rangeBad.forms.length) ∧
      ¬ (∀ p ∈ rangeBad.insts, ∀ x ∈ p.2, x < rangeBad.data) ∧
      collapsed4 rangeBad 0 2 ∧
      applyItem4 rangeBad .newDatum = some ⟨2, [2], [(0, [0, 1])], []⟩ ∧
      separable4 (⟨2, [2], [(0, [0, 1])], []⟩ : Regime4) 0 2 := by
  refine ⟨by decide, by decide, ?_, by decide, ⟨⟨0, [none, some 1]⟩, by decide, by decide⟩⟩
  intro c hc
  obtain ⟨a, b, rfl, ha, hb⟩ := ctx_binary4 (r := rangeBad) rfl hc
  rcases slotOk4_one ha with rfl | rfl <;> rcases slotOk4_one hb with rfl | rfl <;> decide

/-- **The form clause of `Wf4` is needed.** `formBad` has its arguments in range but an instance of
an undeclared form. Its pair `(0, 1)` is collapsed, and declaring that form separates it. -/
theorem wf_form_clause_needed :
    (∀ p ∈ formBad.insts, ∀ x ∈ p.2, x < formBad.data) ∧
      ¬ (∀ p ∈ formBad.insts, p.1 < formBad.forms.length) ∧
      collapsed4 formBad 0 1 ∧
      applyItem4 formBad (.newForm 1) = some ⟨1, [1, 1], [(1, [0])], []⟩ ∧
      separable4 (⟨1, [1, 1], [(1, [0])], []⟩ : Regime4) 0 1 := by
  refine ⟨by decide, by decide, ?_, by decide, ⟨⟨1, [none]⟩, by decide, by decide⟩⟩
  intro c hc
  rw [ctx_unary4 (r := formBad) rfl hc]
  decide

/-- Two data, one unary form, both unary instances present. -/
def bothMarked : Regime4 := ⟨2, [1], [(0, [0]), (0, [1])], []⟩
/-- Two data, one unary form, no instance. -/
def unmarked : Regime4 := ⟨2, [1], [], []⟩

/-- **Mention is not sufficient (item level).** Re-admitting the present instance `(0, [0])`, which
mentions datum 0, is an admitted item and leaves the collapsed pair `(0, 1)` collapsed: the item
must also be new (`uncollapse_item_iff_new_mention`). Regime4 has no rules, so the legacy
rule-based fixture is not available; this is the replacement. -/
theorem mention_not_sufficient :
    Wf4 bothMarked ∧ collapsed4 bothMarked 0 1 ∧ (0, [0]) ∈ bothMarked.insts ∧
      (∃ s, applyItem4 bothMarked (.newInst 0 [0]) = some s ∧ collapsed4 s 0 1) := by
  refine ⟨by decide, ?_, by decide, ⟨bothMarked, by decide, ?_⟩⟩ <;>
  · intro c hc
    rw [ctx_unary4 (r := bothMarked) rfl hc]
    decide

/-- **Mention is not sufficient (delta level), and the criterion is exercised.** From `unmarked`,
each of the two mentioning instances uncollapses the pair `(0, 1)` on its own (an instance of
`uncollapse_item_iff_new_mention`), yet the delta that admits both leaves it collapsed. -/
theorem delta_mentions_not_sufficient :
    collapsed4 unmarked 0 1 ∧
      (∃ s, applyItem4 unmarked (.newInst 0 [0]) = some s ∧ ¬ collapsed4 s 0 1) ∧
      applyDelta4 unmarked [.newInst 0 [0], .newInst 0 [1]] = some bothMarked ∧
      collapsed4 bothMarked 0 1 := by
  have hc : collapsed4 unmarked 0 1 := collapsed4_of_no_insts unmarked rfl 0 1
  have happ : applyItem4 unmarked (.newInst 0 [0]) =
      some ⟨2, [1], [(0, [0])], []⟩ := by decide
  refine ⟨hc, ⟨_, happ, ?_⟩, by decide, mention_not_sufficient.2.1⟩
  exact (uncollapse_item_iff_new_mention (by decide) happ (by decide) hc).mpr
    ⟨0, [0], rfl, by decide, Or.inl (by decide)⟩

/-- **The clause `d ≠ d'` is needed in the exact criterion.** With `d = d'` the right-hand side
holds (a new instance mentioning datum 0) while `¬ collapsed4 s 0 0` is false. -/
theorem iff_needs_distinct_pair :
    Wf4 unmarked ∧ collapsed4 unmarked 0 0 ∧
      (∃ s, applyItem4 unmarked (.newInst 0 [0]) = some s ∧ collapsed4 s 0 0) ∧
      (∃ f args, Item4.newInst 0 [0] = .newInst f args ∧ (f, args) ∉ unmarked.insts ∧
        (0 ∈ args ∨ 0 ∈ args)) :=
  ⟨by decide, collapsed4_self _ _, ⟨_, rfl, collapsed4_self _ _⟩,
    ⟨0, [0], rfl, by decide, Or.inl (by decide)⟩⟩

theorem one_instance_fixture_separates :
    separable4 (⟨2, [1], [(0, [0])], []⟩ : Regime4) 0 1 ∧
      separable4 (⟨2, [1], [(0, [0])], []⟩ : Regime4) 0 99 := by
  have happ : applyItem4 unmarked (.newInst 0 [0]) = some ⟨2, [1], [(0, [0])], []⟩ := by decide
  exact ⟨(one_instance_separates_iff_mentions rfl happ (by decide)).mpr (Or.inl (by decide)),
    (one_instance_separates_iff_mentions rfl happ (by decide)).mpr (Or.inl (by decide))⟩

/-! ## 5. Re-collapse and the requirement clause of `validResponse4` -/

/-- `U0_4` after the instance on datum 1. -/
def U0both4 : Regime4 := ⟨2, [1], [(0, [0]), (0, [1])], [(0, 1)]⟩
/-- `U0_4` after a fresh datum and the instance on datum 1. -/
def U0new4 : Regime4 := ⟨3, [1], [(0, [0]), (0, [1])], [(0, 1)]⟩

/-- **A separated pair can be re-collapsed by an instance.** `U0_4` separates `(0, 1)`; admitting
the instance on datum 1 collapses it again. The legacy rule-based re-collapse is not carried:
`Regime4` has no rules. -/
theorem recollapse_by_instance :
    separable4 U0_4 0 1 ∧ applyItem4 U0_4 (.newInst 0 [1]) = some U0both4 ∧
      collapsed4 U0both4 0 1 := by
  refine ⟨⟨⟨0, [none]⟩, by decide, by decide⟩, by decide, ?_⟩
  intro c hc
  rw [ctx_unary4 (r := U0both4) rfl hc]
  decide

/-- A delta whose result collapses an imposed requirement is not a valid response, whatever pair it
separates. -/
theorem not_validResponse4_of_collapsed_req {r s : Regime4} {i j : Nat} {δ : List Item4}
    {q : Nat × Nat} (hq : q ∈ r.reqs) (happ : applyDelta4 r δ = some s)
    (hc : collapsed4 s q.1 q.2) : ¬ validResponse4 r i j δ := by
  rintro ⟨s', hs', _, hreq⟩
  rw [happ] at hs'
  obtain rfl := Option.some.inj hs'
  exact separable4_not_collapsed4 (hreq q hq) hc

/-- A delta whose result collapses its own target is not a valid response. -/
theorem not_validResponse4_of_collapsed_target {r s : Regime4} {i j : Nat} {δ : List Item4}
    (happ : applyDelta4 r δ = some s) (hc : collapsed4 s i j) : ¬ validResponse4 r i j δ := by
  rintro ⟨s', hs', hsep, _⟩
  rw [happ] at hs'
  obtain rfl := Option.some.inj hs'
  exact separable4_not_collapsed4 hsep hc

/-- The target clause bites: the instance re-collapse is not a valid response to its own target. -/
theorem recollapse_not_validResponse4 : ¬ validResponse4 U0_4 0 1 [.newInst 0 [1]] :=
  not_validResponse4_of_collapsed_target (s := U0both4) (by decide) recollapse_by_instance.2.2

/-- **The requirement clause bites.** The delta `newDatum, newInst 0 [1]` separates its target
`(1, 2)` but collapses the imposed requirement `(0, 1)`, so it is not a valid response. -/
theorem recollapse_breaks_requirement :
    applyDelta4 U0_4 [.newDatum, .newInst 0 [1]] = some U0new4 ∧ (0, 1) ∈ U0_4.reqs ∧
      separable4 U0new4 1 2 ∧ collapsed4 U0new4 0 1 ∧
      ¬ validResponse4 U0_4 1 2 [.newDatum, .newInst 0 [1]] := by
  have happ : applyDelta4 U0_4 [.newDatum, .newInst 0 [1]] = some U0new4 := by decide
  have hc : collapsed4 U0new4 0 1 := by
    intro c hc
    rw [ctx_unary4 (r := U0new4) rfl hc]
    decide
  exact ⟨happ, by decide, ⟨⟨0, [none]⟩, by decide, by decide⟩, hc,
    not_validResponse4_of_collapsed_req (q := (0, 1)) (by decide) happ hc⟩

/-! ## 6. Audit: separability ranges over bare naturals -/

/-- Given only the range clause of `Wf4` (hypothesis `hr`), two unadmitted data are collapsed: no admitted instance can mention them. -/
theorem collapsed4_unadmitted_pair {r : Regime4} (hr : ∀ p ∈ r.insts, ∀ x ∈ p.2, x < r.data)
    {d d' : Nat}
    (hd : r.data ≤ d) (hd' : r.data ≤ d') : collapsed4 r d d' := by
  intro c hc
  have e : ∀ x, r.data ≤ x → ¬ derivable4 r (plug4 c x) := by
    intro x hx hder
    have hmem := mem_plug4_args hc.2.2.1 x
    have := hr _ hder x hmem
    omega
  exact iff_of_false (e d hd) (e d' hd')

/-- **Audit.** `separable4` takes bare naturals: `U0_4` admits data `0, 1` only, yet `0` is
separable from the unadmitted `99`, while the unadmitted `98, 99` are collapsed. A claim about
admitted distinctions needs its own range hypothesis. -/
theorem separable4_unadmitted_audit :
    ¬ 99 < U0_4.data ∧ separable4 U0_4 0 99 ∧ Wf4 U0_4 ∧ collapsed4 U0_4 98 99 :=
  ⟨by decide, ⟨⟨0, [none]⟩, by decide, by decide⟩, by decide,
    collapsed4_unadmitted_pair (by decide) (by decide) (by decide)⟩

/-! ## 7. Families of regimes -/

/-- Collapse in a family of regimes: collapsed in every member, comparing the same raw indices. -/
def collapsedIn4 (S : List Regime4) (d d' : Nat) : Prop :=
  ∀ r ∈ S, collapsed4 r d d'

theorem collapsedIn4_cons (r' : Regime4) (S : List Regime4) (d d' : Nat) :
    collapsedIn4 (r' :: S) d d' ↔ collapsed4 r' d d' ∧ collapsedIn4 S d d' :=
  List.forall_mem_cons

/-- **Family criterion.** If the family `S` collapses `d, d'`, adding the regime `r'` uncollapses the
pair exactly when `r'` separates it. -/
theorem family_uncollapse_iff_separates (r' : Regime4) (S : List Regime4) {d d' : Nat}
    (hS : collapsedIn4 S d d') : ¬ collapsedIn4 (r' :: S) d d' ↔ separable4 r' d d' := by
  rw [separable4_iff_not_collapsed4, collapsedIn4_cons]
  constructor
  · exact fun h hc => h ⟨hc, hS⟩
  · exact fun h hc => h hc.1

/-- Three data, one unary mark on datum 0. -/
def markA : Regime4 := ⟨3, [1], [(0, [0])], []⟩

/-- The datum renaming that swaps 0 and 1 on three data, as a `Ren4` of `Regime4Renaming`. -/
def swapRen01 : Ren4 3 where
  f := swap01_4
  g := swap01_4
  fg := by
    intro x
    by_cases h0 : x = 0
    · subst h0; decide
    · by_cases h1 : x = 1
      · subst h1; decide
      · simp [swap01_4, h0, h1]
  gf := by
    intro x
    by_cases h0 : x = 0
    · subst h0; decide
    · by_cases h1 : x = 1
      · subst h1; decide
      · simp [swap01_4, h0, h1]
  fbound := by decide
  gbound := by decide

/-- `markA` renamed by `swapRen01`: the mark sits on datum 1. -/
def markB : Regime4 := mapData4 swapRen01.f markA

/-- **Family index dependence.** `markB` is `markA` renamed, yet the raw pair `(1, 2)` is collapsed in
`markA` and separated in `markB`, so the raw-index family `[markA, markB]` fails to collapse it.
Along the renaming the pair `(swap 1, swap 2)` is collapsed in `markB`
(`Regime4Renaming.collapsed4_mapData`). -/
theorem family_index_dependence :
    markB = ⟨3, [1], [(0, [1])], []⟩ ∧ collapsed4 markA 1 2 ∧ separable4 markB 1 2 ∧
      collapsed4 markB (swapRen01.f 1) (swapRen01.f 2) ∧ ¬ collapsedIn4 [markA, markB] 1 2 := by
  have hA : collapsed4 markA 1 2 := by
    intro c hc
    rw [ctx_unary4 (r := markA) rfl hc]
    decide
  have hB : separable4 markB 1 2 := ⟨⟨0, [none]⟩, by decide, by decide⟩
  refine ⟨by decide, hA, hB, (collapsed4_mapData swapRen01 markA rfl 1 2).mpr hA, ?_⟩
  intro h
  exact separable4_not_collapsed4 hB (h markB (by simp))

/-- Collapse in a presentation-relative family: each member carries the map from the family's
indices to its own presentation (an admitted supply, not derived). -/
def collapsedInR4 (S : List (Regime4 × (Nat → Nat))) (d d' : Nat) : Prop :=
  ∀ p ∈ S, collapsed4 p.1 (p.2 d) (p.2 d')

/-- With the maps carried, the family `[(markA, id), (markB, swap)]` collapses `(1, 2)` again. -/
theorem family_index_repaired : collapsedInR4 [(markA, id), (markB, swapRen01.f)] 1 2 := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact family_index_dependence.2.1
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact family_index_dependence.2.2.2.1
    · cases hp

/-- A renamed copy of a member, carried with the composed map, cannot uncollapse a presentation-
relative family. -/
theorem collapsedInR4_rename_cons {S : List (Regime4 × (Nat → Nat))} {d d' : Nat}
    (hS : collapsedInR4 S d d') {r : Regime4} {ρ : Nat → Nat} (hm : (r, ρ) ∈ S) {n : Nat}
    (σ : Ren4 n) (hn : r.data = n) :
    collapsedInR4 ((mapData4 σ.f r, σ.f ∘ ρ) :: S) d d' := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact (collapsed4_mapData σ r hn (ρ d) (ρ d')).mpr (hS _ hm)
  · exact hS p hp

/-! ## 8. The genesis floor: two items -/

/-- Any delta from a regime with no forms and no instances that ends with an instance is at least
two items long: an instance needs a declared form first. -/
theorem genesis_delta_length :
    ∀ (δ : List Item4) {r s : Regime4}, applyDelta4 r δ = some s → r.forms = [] → r.insts = [] →
      s.insts ≠ [] → 2 ≤ δ.length
  | [], r, s, h, _, hi, hs => by
      obtain rfl : s = r := (Option.some.inj h).symm
      exact absurd hi hs
  | it :: rest, r, s, h, hf, hi, hs => by
      rw [applyDelta4_cons] at h
      cases ha : applyItem4 r it with
      | none => rw [ha] at h; cases h
      | some t =>
          rw [ha] at h
          cases it with
          | newDatum =>
              obtain rfl := applyItem4_newDatum_eq ha
              have := genesis_delta_length rest h hf hi hs
              rw [List.length_cons]; omega
          | newForm a =>
              obtain ⟨_, rfl⟩ := applyItem4_newForm_eq ha
              cases rest with
              | nil =>
                  obtain rfl : s = { r with forms := r.forms ++ [a] } :=
                    (Option.some.inj h).symm
                  exact absurd hi hs
              | cons _ _ => simp
          | newInst f args =>
              obtain ⟨hg, _⟩ := applyItem4_newInst_eq ha
              have := hg.1
              rw [hf] at this
              cases this

/-- **Genesis floor.** Task: separate any pair `i, j` by an admitted delta starting from a regime
with no declared form and no admitted instance (any data, any requirements). Comparison class: every
list of items for which `applyDelta4` succeeds and whose result separates the pair, of any length
and any content. Cost measure: the
number of items. Every such delta has at least two items. DER-07 (`cost1_insufficient_general`)
states the length-one case for the fixed regime `R2L4` and the pair `(0, 1)` and, for two items,
uniqueness under arity weights; the floor here is for every genesis regime, pair and length. -/
theorem genesis_floor_two_items {r s : Regime4} {i j : Nat} (δ : List Item4)
    (hf : r.forms = []) (hi : r.insts = []) (happ : applyDelta4 r δ = some s)
    (hsep : separable4 s i j) : 2 ≤ δ.length :=
  genesis_delta_length δ happ hf hi (fun he => no_insts_no_separation4 he hsep)

/-- The floor for valid responses (the requirement clause plays no part in the floor). -/
theorem genesis_valid_response_floor {r : Regime4} {i j : Nat} (δ : List Item4)
    (hf : r.forms = []) (hi : r.insts = []) (hv : validResponse4 r i j δ) : 2 ≤ δ.length := by
  obtain ⟨_, happ, hsep, _⟩ := hv
  exact genesis_floor_two_items δ hf hi happ hsep

/-- Attainment: two items suffice on the genesis regime `R2L4`, so the floor is a minimum for the
task, class and cost measure above. -/
theorem genesis_two_items_attained :
    R2L4.forms = [] ∧ R2L4.insts = [] ∧ validResponse4 R2L4 0 1 [.newForm 1, .newInst 0 [0]] :=
  ⟨rfl, rfl, ⟨U0_4, by decide, ⟨⟨0, [none]⟩, by decide, by decide⟩,
    fun q hq => by
      have : q = (0, 1) := by simpa [R2L4] using hq
      subst this
      exact ⟨⟨0, [none]⟩, by decide, by decide⟩⟩⟩

/-- **The floor needs "no form".** With one form already declared, one item separates. -/
theorem genesis_floor_needs_no_form :
    R2L4.insts = [] ∧ ({ R2L4 with forms := [1] } : Regime4).forms ≠ [] ∧
      validResponse4 { R2L4 with forms := [1] } 0 1 [.newInst 0 [0]] ∧
      ([Item4.newInst 0 [0]] : List Item4).length < 2 := by
  refine ⟨rfl, by decide, ⟨⟨2, [1], [(0, [0])], [(0, 1)]⟩, by decide, ?_, ?_⟩, by decide⟩
  · exact ⟨⟨0, [none]⟩, by decide, by decide⟩
  · intro q hq
    have : q = (0, 1) := by simpa [R2L4] using hq
    subst this
    exact ⟨⟨0, [none]⟩, by decide, by decide⟩

/-- **The floor needs "no instance".** A regime with an instance but no form (ill-formed, but a
`Regime4`) is separated by one item that declares the form. -/
theorem genesis_floor_needs_no_instance :
    ({ R2L4 with insts := [(0, [0])] } : Regime4).forms = [] ∧
      ({ R2L4 with insts := [(0, [0])] } : Regime4).insts ≠ [] ∧
      applyDelta4 { R2L4 with insts := [(0, [0])] } [.newForm 1] =
        some ⟨2, [1], [(0, [0])], [(0, 1)]⟩ ∧
      separable4 (⟨2, [1], [(0, [0])], [(0, 1)]⟩ : Regime4) 0 1 ∧
      ([Item4.newForm 1] : List Item4).length < 2 :=
  ⟨rfl, by decide, by decide, ⟨⟨0, [none]⟩, by decide, by decide⟩, by decide⟩

end WitnessedDifference.Regime4Uncollapse
