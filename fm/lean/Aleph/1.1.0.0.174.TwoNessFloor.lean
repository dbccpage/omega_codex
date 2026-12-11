import Aleph.«1.1.0.0.153.RungIso»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/TwoNessFloor.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Two-ness floor and step-keep over all histories

Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b, files
`research/second_profile/lean/SecondProfile/Stage.lean` (`holdsTwo_parts`, `step_parts_le`,
`replay_parts_le`, `twoness_needs_four`, `twoness_at_four`),
`research/second_profile/lean/SecondProfile/Keep.lean` (`holdsTwo_step_keep`,
`twoness_lost_by_inst`, `twoness_lost_by_rule`) and
`research/second_profile/lean/SecondProfile/Classes.lean` (`Reps`, `reps_iso`,
`holdsTwo_of_reps`, `reps_of_no_insts`, `no_twoness_without_insts`).

Layer: structural obstruction. The module states that a regime holding two needs a minimum
stock of components, that no accepted history from `genesisRegime` reaches two-ness in fewer
than four events, and which event kinds keep it. It is not an operational specification
(`stepRung` and `replayRung` are WdpBatch9's fixed functions, read as mathematical objects) and
not a performed witnessing.

Built on `WitnessedDifference.RungIso` (`HoldsTwo`, `Iso`, `separable_iso`, `collapsed_iso`,
`step_cases`, `exhausted_of_no_inst`, `ctx_of_single_unary`, `twoPoint`, `wf`) and on
WdpBatch9 (`stepRung`, `replayRung`, `insertNew`, `genesisRegime`, `baseR2L`, `baseR2F`).
RungIso's `HoldsTwo`, `holdsTwo_iso`, `holdsTwo_iff_distinguishes` and `Exhausted` are cited, not
restated. The histories `twoNessFromEmpty4` and `twoNessFromR2L2` are WdpBatch11's.

## What is new here

1. `holdsTwo_parts`: a regime holding two has at least two data, one form and one instance
   (no `wf` hypothesis). `step_parts_le` and `replay_parts_le` count `data + |forms| + |insts|`
   (the three components that two-ness needs); `step_formInst_le` and `replay_formInst_le`
   count `|forms| + |insts|`. WdpBatch9's `stepRung_elems_le` and `replayRung_elems_le` say a
   five-component count never falls; these say the three-component count rises by at most one
   per event. They do not follow from those.
2. The floor: `twoness_needs_four` (every accepted history from `genesisRegime` reaching a
   regime that holds two has at least four events), `twoness_floor_attained` (the history
   `twoNessFromEmpty4` has four events and reaches one), and the base variants
   `twoness_floor_from_base`, `twoness_needs_two_from_R2L`, `twoness_needs_two_from_R2F`,
   `twoness_from_R2L_attained`, `twoness_from_R2F_attained`.
3. `holdsTwo_extend`, `holdsTwo_step_keep`: supply, datum, form and impose events keep
   `HoldsTwo` on every regime. `twoness_lost_by_inst`, `twoness_lost_by_rule`,
   `twoness_lost_by_rule_single_form`, `rule_loss_needs_single_form`: an instance or a
   uniform rule can lose it, and the rule loss needs a single form.
4. `Reps`, `reps_iso`, `holdsTwo_of_reps`, `reps_of_no_insts`, `no_twoness_without_insts`,
   with fixtures `reps_twoPoint`, `reps_length_one_no_twoness`.

Relation to `WdpBatch11.rung9_twoness_observational_classes_and_stage_bounds`: that theorem
checks, by `decide`, two fixed histories and the Boolean reading `holdsTwoBool` (a unary
reading of the regime, see `RungIso.unary_reading_differs`): length four, a prefix of length
three without two-ness, a two-event history from `baseR2L`. Here the reading is the Prop
`HoldsTwo` over well-formed contexts, and the bound is a statement about every accepted
history, not about the listed ones. The Boolean reading is related to the Prop reading by
`holdsTwoBool_to_holdsTwo` (under `wf`, the Boolean reading implies `HoldsTwo`) and
`bool_floor` (so every accepted history from `genesisRegime` reaching a regime with
`holdsTwoBool = true` has at least four events; this covers the prefix claim there for the
Boolean reading, since every shorter history fails to reach it). The converse fails and the
`wf` hypothesis is needed: `readings_differ_wf`, `readings_differ_not_wf` and `readings_differ_not_wf_regime` (without `wf`, the
regime `unaryOnBinary` has Boolean reading `true` and does not hold two).

## Admissions, by name

* `S0_lean_core_host`: Lean 4.33 core as host logic.
* `M2_indexed_context_family`: `HoldsTwo` quantifies over well-formed contexts `RungCtx` of a
  regime (RungIso's `wfCtx`).
* `M3_step_history_dynamics`: `stepRung` and `replayRung` index regimes by event histories.
* `S5_additive_cost_target`: the floor is a minimum of an event count.
* Chosen carrier: `RungRegime`, data indexed by `Nat`, components as `List`.
* Chosen readout: `derivableRung` (instance membership or a uniform rule) at a plugged
  context; two-ness is `RungIso.HoldsTwo`.
* `DecidableEq` on `Nat × List Nat` and on `Nat` (through `insertNew`).
* The isomorphism in `reps_iso` is supplied (RungIso's `Iso`); no theorem builds one.
* The two measures `parts`, `formInst` are chosen by this module as potential functions.

## Minima

`twoness_needs_four` with `twoness_floor_attained`: task, reach from `genesisRegime` a regime
for which `HoldsTwo` holds; comparison class, all histories `h` with
`replayRung h genesisRegime = some t` (every event accepted, any events, any length); cost
measure, the number of events `h.length`; the value is four. The base variants: same task from
`baseR2L` or from `baseR2F`, same class and cost, value two (the bound `twoness_floor_from_base`
holds from any base). These are minima over that class only: they say nothing about other
bases, other event sets or other costs, and `genesisRegime` is a different base from
`baseR2L` (two data and a requirement already present).

## Negative fixtures

* `twoness_lost_by_inst`, `twoness_lost_by_rule`: the keep theorem needs its exclusion of
  instance and rule events.
* `rule_loss_needs_single_form`: `twoness_lost_by_rule_single_form` needs one form only.
* `reps_length_one_no_twoness`: `holdsTwo_of_reps` needs its two-entry hypothesis.
* `base_history_rejected_from_genesis`: the two-event history of the other bases is rejected
  from `genesisRegime`; the value two does not transfer to it.

## Differences from the source

* The source reconstructs its own kernel; here RungIso and WdpBatch9 carry it. The source
  `HoldsTwo` is stated over its own kernel's admitted data; here the ranges are `d < r.data`.
* `holdsTwo_parts` is stated without `wf`; the source statement is the same. The source's
  statement of the base variants (at least two events from readings L and F) is carried as
  `twoness_needs_two_from_R2L` and `twoness_needs_two_from_R2F`.
* The step bound is stated for two measures; the source has one.
* `holdsTwo_iso` is not restated; it is RungIso's.

## Not carried, OPEN or OWED

* No statement counts observational classes as a number; no two representative lists of one
  regime are shown to have the same length.
* The converse of `holdsTwoBool_to_holdsTwo` (false, see `readings_differ_wf`).
* Nothing about floors for the other rungs' targets, or for histories with rejected events.
-/

namespace WitnessedDifference.TwoNessFloor

open WitnessedDifference.WdpBatch9
open WitnessedDifference.WdpBatch11 (twoNessFromEmpty4 twoNessFromR2L2 holdsTwoBool)
open WitnessedDifference.RungIso

/-! ## 1. What two-ness needs -/

/-- The three-component count. -/
def parts (r : RungRegime) : Nat := r.data + r.forms.length + r.insts.length

/-- The two-component count: forms plus instances. -/
def formInst (r : RungRegime) : Nat := r.forms.length + r.insts.length

/-- A regime holding two has at least two data, one form and one instance. -/
theorem holdsTwo_parts {r : RungRegime} (h : HoldsTwo r) :
    2 ≤ r.data ∧ 1 ≤ r.forms.length ∧ 1 ≤ r.insts.length := by
  obtain ⟨d, d', hd, hd', c, ⟨hcf, _, _, _⟩, hne⟩ := h
  refine ⟨?_, by omega, ?_⟩
  · cases Nat.decEq d d' with
    | isTrue e => subst e; exact absurd Iff.rfl hne
    | isFalse e => omega
  · cases hl : r.insts with
    | nil =>
      exfalso
      apply hne
      have key : ∀ x, derivableRung r (plugCtx c x) ↔ c.form ∈ r.rules := by
        intro x
        constructor
        · intro hx
          cases hx with
          | inl hx => rw [hl] at hx; cases hx
          | inr hx => exact hx
        · exact Or.inr
      exact (key d).trans (key d').symm
    | cons x xs => exact Nat.succ_le_succ (Nat.zero_le _)

/-- Deduplicating insertion adds at most one entry. -/
theorem insertNew_length_le_succ {α : Type} [DecidableEq α] (l : List α) (a : α) :
    (insertNew l a).length ≤ l.length + 1 := by
  cases insertNew_eq_or_succ l a with
  | inl h => rw [h]; exact Nat.le_succ _
  | inr h => rw [h]; exact Nat.le_refl _

/-- Both counts rise by at most one along an accepted event. -/
theorem step_counts_le {r r' : RungRegime} {e : RungEvent} (h : stepRung r e = some r') :
    parts r' ≤ parts r + 1 ∧ formInst r' ≤ formInst r + 1 := by
  rcases step_cases h with
    ⟨_, _, hr⟩ | ⟨_, hr⟩ | ⟨a, _, _, hr⟩ | ⟨f, args, _, _, hr⟩ | ⟨f, _, _, hr⟩ | ⟨i, j, _, _, hr⟩
  · subst hr; exact ⟨Nat.le_succ _, Nat.le_succ _⟩
  · subst hr; simp only [parts, formInst]; exact ⟨by omega, by omega⟩
  · subst hr
    simp only [parts, formInst, List.length_append, List.length_cons, List.length_nil]
    exact ⟨by omega, by omega⟩
  · subst hr
    have := insertNew_length_le_succ r.insts (f, args)
    simp only [parts, formInst]
    exact ⟨by omega, by omega⟩
  · subst hr; simp only [parts, formInst]; exact ⟨by omega, by omega⟩
  · subst hr; simp only [parts, formInst]; exact ⟨by omega, by omega⟩

/-- Each accepted event raises `data + |forms| + |insts|` by at most one. -/
theorem step_parts_le {r r' : RungRegime} {e : RungEvent} (h : stepRung r e = some r') :
    parts r' ≤ parts r + 1 :=
  (step_counts_le h).1

/-- Each accepted event raises `|forms| + |insts|` by at most one. -/
theorem step_formInst_le {r r' : RungRegime} {e : RungEvent} (h : stepRung r e = some r') :
    formInst r' ≤ formInst r + 1 :=
  (step_counts_le h).2

/-- A measure raised by at most one per accepted event is raised by at most the history
length along a replay. -/
theorem replay_measure_le (m : RungRegime → Nat)
    (hs : ∀ r r' e, stepRung r e = some r' → m r' ≤ m r + 1) :
    ∀ (h : List RungEvent) (b t : RungRegime), replayRung h b = some t →
      m t ≤ m b + h.length := by
  intro h
  induction h with
  | nil =>
    intro b t hr
    have e : b = t := Option.some.inj hr
    subst e
    exact Nat.le_add_right _ _
  | cons e es ih =>
    intro b t hr
    simp only [replayRung, List.foldlM] at hr
    cases hst : stepRung b e with
    | none => rw [hst] at hr; cases hr
    | some u =>
      rw [hst] at hr
      have h1 := ih u t hr
      have h2 := hs b u e hst
      simp only [List.length_cons]
      omega

/-- A history raises `data + |forms| + |insts|` by at most its length. -/
theorem replay_parts_le (h : List RungEvent) {b t : RungRegime}
    (hr : replayRung h b = some t) : parts t ≤ parts b + h.length :=
  replay_measure_le parts (fun _ _ _ hs => step_parts_le hs) h b t hr

/-- A history raises `|forms| + |insts|` by at most its length. -/
theorem replay_formInst_le (h : List RungEvent) {b t : RungRegime}
    (hr : replayRung h b = some t) : formInst t ≤ formInst b + h.length :=
  replay_measure_le formInst (fun _ _ _ hs => step_formInst_le hs) h b t hr

/-! ## 2. The floor -/

/-- The floor over every accepted history from `genesisRegime`: reaching a regime that holds
two takes at least four events. Task: reach `HoldsTwo`; class: accepted histories from
`genesisRegime`; cost: event count. -/
theorem twoness_needs_four (h : List RungEvent) {t : RungRegime}
    (hr : replayRung h genesisRegime = some t) (ht : HoldsTwo t) : 4 ≤ h.length := by
  have h1 := replay_parts_le h hr
  have h2 := holdsTwo_parts ht
  have h0 : parts genesisRegime = 0 := rfl
  simp only [parts] at h1 h0
  omega

/-- The floor from any base: the `|forms| + |insts|` count of the base plus the history
length is at least two. -/
theorem twoness_floor_from_base (h : List RungEvent) {b t : RungRegime}
    (hr : replayRung h b = some t) (ht : HoldsTwo t) : 2 ≤ formInst b + h.length := by
  have h1 := replay_formInst_le h hr
  have h2 := holdsTwo_parts ht
  simp only [formInst] at h1 ⊢
  omega

/-- From `baseR2L` at least two events are needed. -/
theorem twoness_needs_two_from_R2L (h : List RungEvent) {t : RungRegime}
    (hr : replayRung h baseR2L = some t) (ht : HoldsTwo t) : 2 ≤ h.length := by
  have := twoness_floor_from_base h hr ht
  have h0 : formInst baseR2L = 0 := rfl
  omega

/-- From `baseR2F` at least two events are needed. -/
theorem twoness_needs_two_from_R2F (h : List RungEvent) {t : RungRegime}
    (hr : replayRung h baseR2F = some t) (ht : HoldsTwo t) : 2 ≤ h.length := by
  have := twoness_floor_from_base h hr ht
  have h0 : formInst baseR2F = 0 := rfl
  omega

/-- A list lookup inside the left part of an append. -/
theorem getD_append_lt_list (l ex : List Nat) {i : Nat} (h : i < l.length) :
    (l ++ ex).getD i 0 = l.getD i 0 := by
  induction l generalizing i with
  | nil => exact absurd h (Nat.not_lt_zero i)
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih (Nat.lt_of_succ_lt_succ h)

/-- The two data `0` and `1` of `twoPoint` are separated by the context `⟨0, [none]⟩`. -/
theorem twoPoint_holdsTwo : HoldsTwo twoPoint :=
  ⟨0, 1, by decide, by decide, ⟨0, [none]⟩, by decide, by decide⟩

/-- Extending a regime by data, forms and requirements while keeping instances and rules
keeps `HoldsTwo`. -/
theorem holdsTwo_extend {r r' : RungRegime} (hd : r.data ≤ r'.data)
    (hf : ∃ ex, r'.forms = r.forms ++ ex) (hi : r'.insts = r.insts)
    (hr : r'.rules = r.rules) : HoldsTwo r → HoldsTwo r' := by
  intro ⟨d, d', hd1, hd2, c, ⟨h1, h2, h3, h4⟩, hne⟩
  obtain ⟨ex, hex⟩ := hf
  have hlen : c.form < r'.forms.length := by
    rw [hex, List.length_append]; omega
  have hget : r'.forms.getD c.form 0 = r.forms.getD c.form 0 := by
    rw [hex]; exact getD_append_lt_list r.forms ex h1
  have hder : ∀ i, derivableRung r' i ↔ derivableRung r i := by
    intro i; unfold derivableRung; rw [hi, hr]
  refine ⟨d, d', Nat.lt_of_lt_of_le hd1 hd, Nat.lt_of_lt_of_le hd2 hd, c,
    ⟨hlen, by rw [hget]; exact h2, h3, ?_⟩, fun hh => hne ⟨?_, ?_⟩⟩
  · intro s hs
    cases s with
    | none => trivial
    | some x => exact Nat.lt_of_lt_of_le (h4 _ hs) hd
  · intro hx; exact (hder _).1 (hh.1 ((hder _).2 hx))
  · intro hx; exact (hder _).1 (hh.2 ((hder _).2 hx))

/-- Attainment: `twoNessFromEmpty4` has four events and reaches a regime holding two. -/
theorem twoness_floor_attained :
    twoNessFromEmpty4.length = 4 ∧
    replayRung twoNessFromEmpty4 genesisRegime = some twoPoint ∧ HoldsTwo twoPoint :=
  ⟨by decide, by decide, twoPoint_holdsTwo⟩

/-- Attainment from `baseR2L` in two events. -/
theorem twoness_from_R2L_attained :
    twoNessFromR2L2.length = 2 ∧
    replayRung twoNessFromR2L2 baseR2L = some ⟨2, [1], [(0, [0])], [], [(0, 1)]⟩ ∧
    HoldsTwo (⟨2, [1], [(0, [0])], [], [(0, 1)]⟩ : RungRegime) :=
  ⟨by decide, by decide,
    holdsTwo_extend (r := twoPoint) (by decide) ⟨[], rfl⟩ rfl rfl twoPoint_holdsTwo⟩

/-- Attainment from `baseR2F` in two events. -/
theorem twoness_from_R2F_attained :
    twoNessFromR2L2.length = 2 ∧
    replayRung twoNessFromR2L2 baseR2F = some ⟨3, [1], [(0, [0])], [], [(1, 2)]⟩ ∧
    HoldsTwo (⟨3, [1], [(0, [0])], [], [(1, 2)]⟩ : RungRegime) :=
  ⟨by decide, by decide,
    holdsTwo_extend (r := twoPoint) (by decide) ⟨[], rfl⟩ rfl rfl twoPoint_holdsTwo⟩

/-- Fixture: the two-event history of the other bases is rejected from `genesisRegime`
(its instance names a datum that is not admitted there), so the base variants of the floor do
not transfer to `genesisRegime`. -/
theorem base_history_rejected_from_genesis :
    replayRung twoNessFromR2L2 genesisRegime = none := by
  decide

/-! ## 3. Keep and lose -/

/-- Supply, datum, form and impose events keep two-ness on every regime. -/
theorem holdsTwo_step_keep {r r' : RungRegime} {e : RungEvent}
    (hs : stepRung r e = some r') (hI : ∀ f args, e ≠ .admitInst f args)
    (hR : ∀ f, e ≠ .admitRuleAll f) : HoldsTwo r → HoldsTwo r' := by
  rcases step_cases hs with
    ⟨_, _, hr⟩ | ⟨_, hr⟩ | ⟨a, _, _, hr⟩ | ⟨f, args, he, _⟩ | ⟨f, he, _⟩ | ⟨i, j, _, _, hr⟩
  · subst hr; exact id
  · subst hr; exact holdsTwo_extend (Nat.le_succ _) ⟨[], (List.append_nil _).symm⟩ rfl rfl
  · subst hr; exact holdsTwo_extend (Nat.le_refl _) ⟨[a], rfl⟩ rfl rfl
  · exact absurd he (hI f args)
  · exact absurd he (hR f)
  · subst hr; exact holdsTwo_extend (Nat.le_refl _) ⟨[], (List.append_nil _).symm⟩ rfl rfl

/-- A regime in which a rule covers every admitted form does not hold two. -/
theorem not_holdsTwo_of_rule_covers {r : RungRegime}
    (hall : ∀ f, f < r.forms.length → f ∈ r.rules) : ¬ HoldsTwo r := by
  intro ⟨d, d', _, _, c, hc, hne⟩
  have hr := hall c.form hc.1
  exact hne ⟨fun _ => Or.inr hr, fun _ => Or.inr hr⟩

/-- `twoPoint` is a well-formed two-datum regime holding two, and admitting the instance
`0 [1]` leaves a regime that does not. -/
theorem twoness_lost_by_inst :
    wf twoPoint ∧ twoPoint.data = 2 ∧ HoldsTwo twoPoint ∧
    ∃ r', stepRung twoPoint (.admitInst 0 [1]) = some r' ∧ ¬ HoldsTwo r' := by
  refine ⟨by decide, rfl, twoPoint_holdsTwo,
    ⟨2, [1], [(0, [0]), (0, [1])], [], []⟩, by decide, ?_⟩
  intro ⟨d, d', hd, hd', c, hc, hne⟩
  have hc0 : c = ⟨0, [none]⟩ := ctx_of_single_unary (r := ⟨2, [1], [(0, [0]), (0, [1])], [], []⟩)
    rfl hc
  have key : ∀ x, x < 2 → derivableRung
      (⟨2, [1], [(0, [0]), (0, [1])], [], []⟩ : RungRegime) (plugCtx c x) := by
    intro x hx
    have hx' : x = 0 ∨ x = 1 := by omega
    rw [hc0]
    rcases hx' with rfl | rfl <;> decide
  have hd2 : d < 2 := hd
  have hd2' : d' < 2 := hd'
  exact hne ⟨fun _ => key d' hd2', fun _ => key d hd2⟩

/-- Admitting a uniform rule on form `0` of a one-form regime leaves a regime that does not
hold two. -/
theorem twoness_lost_by_rule_single_form {r r' : RungRegime} (hf : r.forms.length = 1)
    (hs : stepRung r (.admitRuleAll 0) = some r') : ¬ HoldsTwo r' := by
  rcases step_cases hs with
    ⟨_, he, _⟩ | ⟨he, _⟩ | ⟨_, he, _⟩ | ⟨_, _, he, _⟩ | ⟨f, he, _, hr⟩ | ⟨_, _, he, _⟩
  all_goals first | (exact RungEvent.noConfusion he) | skip
  have hf0 : f = 0 := RungEvent.admitRuleAll.inj he |>.symm
  subst hf0
  subst hr
  apply not_holdsTwo_of_rule_covers
  intro g hg
  have hg0 : g = 0 := by
    have : g < 1 := by rw [← hf]; exact hg
    omega
  subst hg0
  exact (mem_insertNew (l := r.rules) (a := 0) (x := 0)).2 (Or.inr rfl)

/-- The same loss on the fixture `twoPoint`. -/
theorem twoness_lost_by_rule :
    HoldsTwo twoPoint ∧ ∃ r', stepRung twoPoint (.admitRuleAll 0) = some r' ∧ ¬ HoldsTwo r' :=
  ⟨twoPoint_holdsTwo, ⟨2, [1], [(0, [0])], [0], []⟩, by decide,
    twoness_lost_by_rule_single_form (r := twoPoint) rfl (by decide)⟩

/-- With two forms, the same event keeps two-ness: the loss needs a single form. -/
theorem rule_loss_needs_single_form :
    ∃ r r' : RungRegime, HoldsTwo r ∧ stepRung r (.admitRuleAll 0) = some r' ∧ HoldsTwo r' := by
  refine ⟨⟨2, [1, 1], [(1, [0])], [], []⟩, ⟨2, [1, 1], [(1, [0])], [0], []⟩, ?_, by decide, ?_⟩
  · exact ⟨0, 1, by decide, by decide, ⟨1, [none]⟩, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, ⟨1, [none]⟩, by decide, by decide⟩

/-! ## 4. Representative lists -/

/-- A representative list: admitted entries, any two at different positions separable, every
admitted datum collapsed with some entry. -/
def Reps (r : RungRegime) (l : List Nat) : Prop :=
  (∀ x ∈ l, x < r.data) ∧ l.Pairwise (separable r) ∧
    ∀ d, d < r.data → ∃ x ∈ l, collapsed r d x

/-- A representative list is carried by the data map to a representative list of the target,
of the same length. -/
theorem reps_iso {r s : RungRegime} (σ : Iso r s) {l : List Nat} (h : Reps r l) :
    Reps s (l.map σ.dmap) ∧ (l.map σ.dmap).length = l.length := by
  obtain ⟨hlt, hpw, hcov⟩ := h
  refine ⟨⟨?_, ?_, ?_⟩, List.length_map _⟩
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := List.mem_map.mp hy
    rw [← hxy]
    exact σ.dmap_lt x (hlt x hx)
  · rw [List.pairwise_map]
    exact hpw.imp_of_mem (fun ha hb hab => (separable_iso σ (hlt _ ha) (hlt _ hb)).1 hab)
  · intro d hd
    have hback : σ.dinv d < r.data := σ.dinv_lt d hd
    obtain ⟨x, hx, hcol⟩ := hcov (σ.dinv d) hback
    refine ⟨σ.dmap x, List.mem_map.mpr ⟨x, hx, rfl⟩, ?_⟩
    have h' := (collapsed_iso σ hback (hlt x hx)).1 hcol
    rw [σ.dmap_dinv d hd] at h'
    exact h'

/-- A representative list with two entries gives two-ness. -/
theorem holdsTwo_of_reps {r : RungRegime} {l : List Nat} (h : Reps r l)
    (hl : 2 ≤ l.length) : HoldsTwo r := by
  obtain ⟨hlt, hpw, _⟩ := h
  match l, hl, hpw with
  | x :: y :: _, _, hpw =>
    exact ⟨x, y, hlt x (List.mem_cons_self ..),
      hlt y (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
      List.rel_of_pairwise_cons hpw (List.mem_cons_self ..)⟩

/-- With no instance and one admitted datum, the datum `0` alone represents every datum. -/
theorem reps_of_no_insts {r : RungRegime} (hi : r.insts = []) (hd : 0 < r.data) :
    Reps r [0] := by
  refine ⟨fun x hx => by rw [List.mem_singleton.mp hx]; exact hd,
    List.pairwise_singleton _ 0, fun d hd' => ⟨0, List.mem_singleton_self 0, ?_⟩⟩
  intro c hc
  have hnone : ∀ p ∈ r.insts, p.1 ≠ c.form := by
    intro p hp; rw [hi] at hp; cases hp
  exact exhausted_of_no_inst hnone c hc rfl d 0 hd' hd

/-- With no instance, no regime holds two. -/
theorem no_twoness_without_insts {r : RungRegime} (hi : r.insts = []) : ¬ HoldsTwo r := by
  intro h
  have := (holdsTwo_parts h).2.2
  rw [hi] at this
  exact Nat.not_succ_le_zero 0 this

/-- Fixture: `[0, 1]` is a representative list of `twoPoint`, of length two. -/
theorem reps_twoPoint : Reps twoPoint [0, 1] := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    cases hx with
    | head => decide
    | tail _ hx => cases hx with
      | head => decide
      | tail _ hx => cases hx
  · exact List.Pairwise.cons (fun y hy => by
      cases hy with
      | head => exact ⟨⟨0, [none]⟩, by decide, by decide⟩
      | tail _ hy => cases hy) (List.Pairwise.cons (fun y hy => by cases hy) List.Pairwise.nil)
  · intro d hd
    have hd' : d = 0 ∨ d = 1 := by
      have : d < 2 := hd
      omega
    rcases hd' with rfl | rfl
    · exact ⟨0, List.mem_cons_self .., fun _ _ => Iff.rfl⟩
    · exact ⟨1, List.mem_cons_of_mem _ (List.mem_cons_self ..), fun _ _ => Iff.rfl⟩

/-- Fixture: a representative list of length one on a regime that does not hold two, so
`holdsTwo_of_reps` needs its length hypothesis. -/
theorem reps_length_one_no_twoness :
    Reps (⟨1, [], [], [], []⟩ : RungRegime) [0] ∧
    ¬ HoldsTwo (⟨1, [], [], [], []⟩ : RungRegime) :=
  ⟨reps_of_no_insts rfl (by decide), no_twoness_without_insts rfl⟩

/-! ## 5. The Boolean reading -/

/-- On a well-formed regime, `holdsTwoBool` implies `HoldsTwo`. -/
theorem holdsTwoBool_to_holdsTwo {r : RungRegime} (hw : wf r) (hb : holdsTwoBool r = true) :
    HoldsTwo r := by
  unfold holdsTwoBool at hb
  obtain ⟨i, hi, hj⟩ := List.any_eq_true.mp hb
  obtain ⟨j, hj', hij⟩ := List.any_eq_true.mp hj
  exact ⟨i, j, List.mem_range.mp hi, List.mem_range.mp hj', unarySeparated_separable hw hij⟩

/-- The floor for the Boolean reading: every accepted history from `genesisRegime` reaching
`holdsTwoBool = true` has at least four events. -/
theorem bool_floor (h : List RungEvent) {t : RungRegime}
    (hr : replayRung h genesisRegime = some t) (hb : holdsTwoBool t = true) : 4 ≤ h.length :=
  twoness_needs_four h hr (holdsTwoBool_to_holdsTwo (wf_replay h (by decide) hr) hb)

/-- The converse fails: `binaryForm` is well formed and holds two, but its Boolean reading
is `false`. -/
theorem readings_differ_wf :
    wf binaryForm ∧ HoldsTwo binaryForm ∧ holdsTwoBool binaryForm = false :=
  ⟨by decide, ⟨0, 1, by decide, by decide, ⟨0, [none, none]⟩, by decide, by decide⟩, by decide⟩

/-- Without `wf` the implication fails: `unaryOnBinary` has Boolean reading `true` but its
data `0` and `1` are not separable. -/
theorem readings_differ_not_wf :
    ¬ wf unaryOnBinary ∧ holdsTwoBool unaryOnBinary = true ∧ ¬ separable unaryOnBinary 0 1 :=
  ⟨unary_reading_differs.2.2.2.1, by decide, unary_reading_differs.2.2.2.2.2⟩

/-- Regime level: `unaryOnBinary` has Boolean reading `true` but does not hold two, so the
`wf` hypothesis of `holdsTwoBool_to_holdsTwo` is needed for the regime reading too. -/
theorem readings_differ_not_wf_regime :
    holdsTwoBool unaryOnBinary = true ∧ ¬ HoldsTwo unaryOnBinary := by
  refine ⟨by decide, ?_⟩
  intro ⟨d, d', _, _, c, ⟨h1, h2, _, _⟩, hne⟩
  have h0 : c.form = 0 := by
    have : c.form < 1 := h1
    omega
  have hlen : c.slots.length = 2 := by
    have e : unaryOnBinary.forms.getD c.form 0 = 2 := by rw [h0]; rfl
    rw [← e]; exact h2
  have key : ∀ x, ¬ derivableRung unaryOnBinary (plugCtx c x) := by
    intro x hx
    cases hx with
    | inl hm =>
      have e : plugCtx c x = (0, [0]) := List.mem_singleton.mp hm
      have hl := congrArg (fun q => q.2.length) e
      simp only [plugCtx, List.length_map, List.length_cons, List.length_nil] at hl
      omega
    | inr hm => cases hm
  exact hne ⟨fun h => absurd h (key d), fun h => absurd h (key d')⟩

end WitnessedDifference.TwoNessFloor
