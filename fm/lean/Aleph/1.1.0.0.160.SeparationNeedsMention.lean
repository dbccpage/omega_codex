import Aleph.«1.1.0.0.153.RungIso»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/SeparationNeedsMention.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Separation needs a mentioning instance

Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b, path
`research/second_response/lean/SecondResponse/Move.lean` (`derivable_inst_unmentioned`,
`separable_inst_unmentioned`, `collapsed_inst_unmentioned`, `collapsed_step_keep`, `step_wf`,
`separation_needs_mention`, `collapse_needs_mention_or_rule`, `moved_pairs_meet_mentions`,
`one_inst_moves_two_pairs`, `response_collapses_a_pair`).

Layer: structural obstruction. The module states which accepted histories can turn a collapsed
pair of data into a separable one (and back): none that holds no instance admission whose
arguments name one of the two data (and, for the way back, no rule admission). It states
nothing about who chooses the events or what they cost, and it does NOT price OWE-07
(operational witness acquisition): a history that does contain a mentioning instance is only
shown to be necessary, not shown to be obtainable. The existing one-step analogue in the
atlas is `Derivation/Mention.lean:collapsed_append_unmentioning` (appending instances that
mention neither datum keeps collapse); the statements here are the per-event and per-history
versions on the replay of `WdpBatch9.stepRung`.

## Carrier and admissions

* Carrier: `WdpBatch9.RungRegime` (data counted in `Nat`, forms, instances, rules and
  requirements as lists), events `RungEvent`, replay `replayRung`. The legacy statements
  are over a per-package restatement of the same kernel; here the reuse is of Omega's own
  functions and of `RungIso.wf`, `wfCtx`, `separable`, `collapsed`.
* `S0_lean_core_host`: Lean 4.33 core.
* `M2_indexed_context_family`: contexts `RungCtx` over a regime; `wfCtx` selects the ones a
  regime reads, `separable` and `collapsed` quantify only over those.
* `M3_step_history_dynamics`: regimes are indexed by event histories.
* Chosen readout: `derivableRung` (instance membership or a held rule) at a plugged context.
* `DecidableEq` on data lists: inherited from `insertNew`; the case splits use
  `Decidable.em`.
* Hypothesis `RungIso.wf` of the base: used by `slots_ok_of_plug_mem`, `collapsed_step_keep`,
  `separation_needs_mention` and `moved_pairs_meet_mentions`; `separation_needs_wf` shows it is needed. The reverse direction
  (`collapse_needs_mention_or_rule`, `separable_step_keep`) carries no `wf` hypothesis.
* The mutation of the history is given, not chosen: nothing here constructs a history.

## What is cited, not restated

`RungIso.wf_step` (every accepted event keeps `wf`; the legacy `step_wf`),
`RungIso.step_cases`, `RungIso.mem_insertNew`, `RungIso.getD_append_lt`,
`RungIso.collapsed_iff_not_separable`, `RungIso.ctx_of_single_unary`,
`WdpBatch9.collapsedRung_of_no_insts`. The legacy `step_wf` is therefore not carried as a
result of this module.

## Content

1. `derivable_inst_unmentioned`: adding an instance that does not mention the plugged datum
   leaves derivability of the plugging as it was. `separable_inst_unmentioned` and
   `collapsed_inst_unmentioned`: an accepted instance admission mentioning neither datum of a
   pair leaves separability and collapse as they were, with no `wf` hypothesis.
2. `collapsed_step_keep`: on a `wf` regime, every accepted event that is not an instance
   admission keeps a collapsed pair collapsed. `separable_step_keep`: the mirror image for
   events that are neither an instance nor a rule admission, with no `wf` hypothesis.
3. `separation_needs_mention` (main result): from a `wf` base, any history the replay accepts
   that turns a collapsed pair `d`, `d'` into a separable one contains
   `admitInst f args` with `d` or `d'` among the arguments.
   `collapse_needs_mention_or_rule`: from any base, any accepted history that turns a
   separable pair into a collapsed one contains such an instance or a rule admission.
   `moved_pairs_meet_mentions`: for a history without a rule admission, either way of moving
   a pair needs a mentioning instance.
4. Countermodels on exhibited regimes: `one_inst_moves_two_pairs` (one instance admission on a
   `wf` regime with three data separates two collapsed pairs at once) and
   `response_collapses_a_pair` (one instance admission separates one collapsed pair and
   collapses a separable pair).

## Negative fixtures

* `separation_needs_wf`: a base that is not `wf` (an instance names a datum not yet admitted),
  a pair collapsed on it, and the history `[admitDatum]`, which holds no instance admission,
  yet the pair is separable afterwards. So `wf r` cannot be dropped from
  `separation_needs_mention`.
* `collapse_needs_rule`: a separable pair that one rule admission collapses with no instance
  admission in the history, so the "or rule" of `collapse_needs_mention_or_rule` cannot be
  dropped.
* `one_inst_moves_two_pairs` and `response_collapses_a_pair` show that one mentioning
  instance can move more than one pair, so the mention in the conclusion cannot be
  strengthened to name both data, or to name a fixed one of them (the instance `[0]` names
  neither `1` nor `2`).
* `separation_instance`: the main result applied to a concrete history.

## Differences from the source and what is not carried

* Restated over Omega's `RungRegime`, whose `wf` also asks for ordered requirements and arity
  at least one; those two clauses are not used by the proofs here.
* `step_wf` is cited (`RungIso.wf_step`), not restated. `collapsed_inst_unmentioned` is derived
  from `separable_inst_unmentioned` through `collapsed_iff_not_separable`.
* `separation_needs_inst` (the one-line corollary) is not carried.
* The legacy `separation_needs_mention` has the history as an explicit argument and the
  rest implicit; the statements here are the same up to binder order.
* Not carried: any statement about which instance a responder picks, about cost, or about
  minima. No minimum or lower bound is stated, so there is no cost measure.
* The statements are over rungs of finite lists of naturals; no real-valued claim.
-/

namespace WitnessedDifference.SeparationNeedsMention

open WitnessedDifference.WdpBatch9
open WitnessedDifference.RungIso

/-! ## 1. Instances that do not mention the pair -/

/-- The datum plugged into a context with a hole occurs among the plugging's arguments. -/
theorem mem_plug_of_hole {c : RungCtx} (h : none ∈ c.slots) (d : Nat) :
    d ∈ (plugCtx c d).2 :=
  List.mem_map.mpr ⟨none, h, rfl⟩

/-- Adding an instance whose arguments miss the plugged datum leaves derivability of the
plugging unchanged. -/
theorem derivable_inst_unmentioned {r : RungRegime} {c : RungCtx} {f : Nat}
    {args : List Nat} {d : Nat} (hh : none ∈ c.slots) (hd : d ∉ args) :
    derivableRung { r with insts := insertNew r.insts (f, args) } (plugCtx c d) ↔
      derivableRung r (plugCtx c d) := by
  show (plugCtx c d ∈ insertNew r.insts (f, args) ∨ (plugCtx c d).1 ∈ r.rules) ↔
    (plugCtx c d ∈ r.insts ∨ (plugCtx c d).1 ∈ r.rules)
  rw [mem_insertNew]
  refine ⟨?_, ?_⟩
  · rintro ((hx | hx) | hx)
    · exact Or.inl hx
    · have hm := mem_plug_of_hole hh d
      rw [hx] at hm
      exact absurd hm hd
    · exact Or.inr hx
  · rintro (hx | hx)
    · exact Or.inl (Or.inl hx)
    · exact Or.inr hx

/-- An accepted instance admission whose arguments mention neither datum of a pair leaves
the pair's separability unchanged. -/
theorem separable_inst_unmentioned {r r' : RungRegime} {f : Nat} {args : List Nat}
    {d d' : Nat} (h : stepRung r (.admitInst f args) = some r') (hd : d ∉ args)
    (hd' : d' ∉ args) : separable r' d d' ↔ separable r d d' := by
  simp only [stepRung] at h
  split at h
  · cases Option.some.inj h
    refine ⟨?_, ?_⟩
    · rintro ⟨c, hc, hne⟩
      exact ⟨c, hc, fun e => hne
        (((derivable_inst_unmentioned hc.2.2.1 hd).trans e).trans
          (derivable_inst_unmentioned hc.2.2.1 hd').symm)⟩
    · rintro ⟨c, hc, hne⟩
      exact ⟨c, hc, fun e => hne
        (((derivable_inst_unmentioned hc.2.2.1 hd).symm.trans e).trans
          (derivable_inst_unmentioned hc.2.2.1 hd'))⟩
  · cases h

/-- The same for collapse. -/
theorem collapsed_inst_unmentioned {r r' : RungRegime} {f : Nat} {args : List Nat}
    {d d' : Nat} (h : stepRung r (.admitInst f args) = some r') (hd : d ∉ args)
    (hd' : d' ∉ args) : collapsed r' d d' ↔ collapsed r d d' :=
  (collapsed_iff_not_separable r' d d').trans
    ((not_congr (separable_inst_unmentioned h hd hd')).trans
      (collapsed_iff_not_separable r d d').symm)

/-! ## 2. Events that are not instance admissions -/

/-- On a `wf` regime, a context whose plugging is a held instance fills its slots with
admitted data only. -/
theorem slots_ok_of_plug_mem {r : RungRegime} (hwf : wf r) {c : RungCtx} {d : Nat}
    (h : plugCtx c d ∈ r.insts) : ∀ s ∈ c.slots, slotOk r.data s := by
  intro s hs
  cases s with
  | none => trivial
  | some x => exact (hwf.1 _ h).2.2 x (List.mem_map.mpr ⟨some x, hs, rfl⟩)

/-- On a `wf` regime, every accepted event that is not an instance admission keeps a
collapsed pair collapsed. -/
theorem collapsed_step_keep {r r' : RungRegime} {e : RungEvent} {d d' : Nat}
    (hwf : wf r) (hi : ∀ f args, e ≠ .admitInst f args)
    (h : stepRung r e = some r') (hc : collapsed r d d') : collapsed r' d d' := by
  rcases step_cases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨a, _, _, rfl⟩ | ⟨f, args, he, _⟩ |
    ⟨g, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · exact hc
  · intro c ⟨hf, hlen, hhole, _⟩
    show derivableRung r (plugCtx c d) ↔ derivableRung r (plugCtx c d')
    cases Decidable.em (plugCtx c d ∈ r.insts) with
    | inl h1 => exact hc c ⟨hf, hlen, hhole, slots_ok_of_plug_mem hwf h1⟩
    | inr h1 =>
      cases Decidable.em (plugCtx c d' ∈ r.insts) with
      | inl h2 => exact hc c ⟨hf, hlen, hhole, slots_ok_of_plug_mem hwf h2⟩
      | inr h2 =>
        exact ⟨fun hx => hx.elim (fun x => absurd x h1) Or.inr,
          fun hx => hx.elim (fun x => absurd x h2) Or.inr⟩
  · intro c ⟨hf, hlen, hhole, hsl⟩
    show derivableRung r (plugCtx c d) ↔ derivableRung r (plugCtx c d')
    cases Nat.lt_or_ge c.form r.forms.length with
    | inl hl =>
      exact hc c ⟨hl, hlen.trans (getD_append_lt r.forms a hl), hhole, hsl⟩
    | inr hl =>
      have no : ∀ x, ¬ derivableRung r (plugCtx c x) := fun x hx =>
        hx.elim (fun y => Nat.not_lt.mpr hl (hwf.1 _ y).1)
          (fun y => Nat.not_lt.mpr hl (hwf.2.1 _ y))
      exact iff_of_false (no d) (no d')
  · exact absurd he (hi f args)
  · intro c hwc
    show (plugCtx c d ∈ r.insts ∨ c.form ∈ insertNew r.rules g) ↔
      (plugCtx c d' ∈ r.insts ∨ c.form ∈ insertNew r.rules g)
    cases Decidable.em (c.form = g) with
    | inl hg =>
      have hm : c.form ∈ insertNew r.rules g := mem_insertNew.mpr (Or.inr hg)
      exact iff_of_true (Or.inr hm) (Or.inr hm)
    | inr hg =>
      have same : ∀ y, (plugCtx c y ∈ r.insts ∨ c.form ∈ insertNew r.rules g) ↔
          derivableRung r (plugCtx c y) := by
        intro y
        rw [mem_insertNew]
        exact ⟨fun hy => hy.elim Or.inl (fun hy => hy.elim Or.inr (fun e => absurd e hg)),
          fun hy => hy.elim Or.inl (fun x => Or.inr (Or.inl x))⟩
      exact (same d).trans ((hc c hwc).trans (same d').symm)
  · exact hc

/-- The mirror image, with no `wf` hypothesis: an accepted event that is neither an instance
nor a rule admission keeps a separable pair separable. -/
theorem separable_step_keep {r r' : RungRegime} {e : RungEvent} {d d' : Nat}
    (hi : ∀ f args, e ≠ .admitInst f args) (hr : ∀ g, e ≠ .admitRuleAll g)
    (h : stepRung r e = some r') (hs : separable r d d') : separable r' d d' := by
  obtain ⟨c, ⟨hf, hlen, hhole, hsl⟩, hne⟩ := hs
  rcases step_cases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨a, _, _, rfl⟩ | ⟨f, args, he, _⟩ |
    ⟨g, he, _⟩ | ⟨_, _, _, _, rfl⟩
  · exact ⟨c, ⟨hf, hlen, hhole, hsl⟩, hne⟩
  · refine ⟨c, ⟨hf, hlen, hhole, fun s hs' => ?_⟩, hne⟩
    cases s with
    | none => trivial
    | some x => exact Nat.lt_succ_of_lt (hsl _ hs')
  · refine ⟨c, ⟨?_, ?_, hhole, hsl⟩, hne⟩
    · show c.form < (r.forms ++ [a]).length
      rw [List.length_append]
      exact Nat.lt_succ_of_lt hf
    · show c.slots.length = (r.forms ++ [a]).getD c.form 0
      rw [getD_append_lt r.forms a hf]
      exact hlen
  · exact absurd he (hi f args)
  · exact absurd he (hr g)
  · exact ⟨c, ⟨hf, hlen, hhole, hsl⟩, hne⟩

/-! ## 3. Histories -/

/-- Split off the first event of an accepted replay. -/
theorem replay_cons {e : RungEvent} {t : List RungEvent} {b r' : RungRegime}
    (h : replayRung (e :: t) b = some r') :
    ∃ r1, stepRung b e = some r1 ∧ replayRung t r1 = some r' := by
  simp only [replayRung, List.foldlM] at h
  cases hs : stepRung b e with
  | none => rw [hs] at h; cases h
  | some r1 => rw [hs] at h; exact ⟨r1, rfl, h⟩

/-- Main result. From a `wf` base, every accepted history that turns a collapsed pair into a
separable one holds an instance admission whose arguments name one of the two data. -/
theorem separation_needs_mention (h : List RungEvent) :
    ∀ {r r' : RungRegime} {d d' : Nat}, wf r → replayRung h r = some r' →
      collapsed r d d' → separable r' d d' →
      ∃ f args, RungEvent.admitInst f args ∈ h ∧ (d ∈ args ∨ d' ∈ args) := by
  induction h with
  | nil =>
    intro r r' d d' _ hrep hc hs
    cases Option.some.inj hrep
    exact absurd hs ((collapsed_iff_not_separable _ d d').mp hc)
  | cons e t ih =>
    intro r r' d d' hwf hrep hc hs
    obtain ⟨r1, h1, ht⟩ := replay_cons hrep
    have lift : (∃ f args, RungEvent.admitInst f args ∈ t ∧ (d ∈ args ∨ d' ∈ args)) →
        ∃ f args, RungEvent.admitInst f args ∈ e :: t ∧ (d ∈ args ∨ d' ∈ args) :=
      fun ⟨f, args, hm, hd⟩ => ⟨f, args, List.mem_cons_of_mem _ hm, hd⟩
    cases e with
    | admitInst f args =>
      cases Decidable.em (d ∈ args ∨ d' ∈ args) with
      | inl hm => exact ⟨f, args, List.mem_cons_self, hm⟩
      | inr hm =>
        exact lift (ih (wf_step hwf h1) ht
          ((collapsed_inst_unmentioned h1 (fun x => hm (Or.inl x))
            (fun x => hm (Or.inr x))).mpr hc) hs)
    | supply x =>
      exact lift (ih (wf_step hwf h1) ht
        (collapsed_step_keep hwf (fun _ _ he => by cases he) h1 hc) hs)
    | admitDatum =>
      exact lift (ih (wf_step hwf h1) ht
        (collapsed_step_keep hwf (fun _ _ he => by cases he) h1 hc) hs)
    | admitForm a =>
      exact lift (ih (wf_step hwf h1) ht
        (collapsed_step_keep hwf (fun _ _ he => by cases he) h1 hc) hs)
    | admitRuleAll g =>
      exact lift (ih (wf_step hwf h1) ht
        (collapsed_step_keep hwf (fun _ _ he => by cases he) h1 hc) hs)
    | impose i j =>
      exact lift (ih (wf_step hwf h1) ht
        (collapsed_step_keep hwf (fun _ _ he => by cases he) h1 hc) hs)

/-- Reverse direction, with no hypothesis on the base: an accepted history that turns a
separable pair into a collapsed one holds a mentioning instance admission or a rule
admission. -/
theorem collapse_needs_mention_or_rule (h : List RungEvent) :
    ∀ {r r' : RungRegime} {d d' : Nat}, replayRung h r = some r' →
      separable r d d' → collapsed r' d d' →
      (∃ f args, RungEvent.admitInst f args ∈ h ∧ (d ∈ args ∨ d' ∈ args)) ∨
        ∃ g, RungEvent.admitRuleAll g ∈ h := by
  induction h with
  | nil =>
    intro r r' d d' hrep hs hc
    cases Option.some.inj hrep
    exact absurd hs ((collapsed_iff_not_separable _ d d').mp hc)
  | cons e t ih =>
    intro r r' d d' hrep hs hc
    obtain ⟨r1, h1, ht⟩ := replay_cons hrep
    have lift : ((∃ f args, RungEvent.admitInst f args ∈ t ∧ (d ∈ args ∨ d' ∈ args)) ∨
          ∃ g, RungEvent.admitRuleAll g ∈ t) →
        (∃ f args, RungEvent.admitInst f args ∈ e :: t ∧ (d ∈ args ∨ d' ∈ args)) ∨
          ∃ g, RungEvent.admitRuleAll g ∈ e :: t := by
      rintro (⟨f, args, hm, hd⟩ | ⟨g, hg⟩)
      · exact Or.inl ⟨f, args, List.mem_cons_of_mem _ hm, hd⟩
      · exact Or.inr ⟨g, List.mem_cons_of_mem _ hg⟩
    cases e with
    | admitInst f args =>
      cases Decidable.em (d ∈ args ∨ d' ∈ args) with
      | inl hm => exact Or.inl ⟨f, args, List.mem_cons_self, hm⟩
      | inr hm =>
        exact lift (ih ht ((separable_inst_unmentioned h1 (fun x => hm (Or.inl x))
          (fun x => hm (Or.inr x))).mpr hs) hc)
    | admitRuleAll g => exact Or.inr ⟨g, List.mem_cons_self⟩
    | supply x =>
      exact lift (ih ht (separable_step_keep (fun _ _ he => by cases he)
        (fun _ he => by cases he) h1 hs) hc)
    | admitDatum =>
      exact lift (ih ht (separable_step_keep (fun _ _ he => by cases he)
        (fun _ he => by cases he) h1 hs) hc)
    | admitForm a =>
      exact lift (ih ht (separable_step_keep (fun _ _ he => by cases he)
        (fun _ he => by cases he) h1 hs) hc)
    | impose i j =>
      exact lift (ih ht (separable_step_keep (fun _ _ he => by cases he)
        (fun _ he => by cases he) h1 hs) hc)

/-- For a `wf` base and a history without a rule admission, either way of moving a pair
needs an instance admission mentioning it. -/
theorem moved_pairs_meet_mentions {h : List RungEvent} {r r' : RungRegime} {d d' : Nat}
    (hwf : wf r) (hrep : replayRung h r = some r')
    (hr : ∀ g, RungEvent.admitRuleAll g ∉ h)
    (hmove : (collapsed r d d' ∧ separable r' d d') ∨
      (separable r d d' ∧ collapsed r' d d')) :
    ∃ f args, RungEvent.admitInst f args ∈ h ∧ (d ∈ args ∨ d' ∈ args) := by
  rcases hmove with ⟨hc, hs⟩ | ⟨hs, hc⟩
  · exact separation_needs_mention h hwf hrep hc hs
  · rcases collapse_needs_mention_or_rule h hrep hs hc with hx | ⟨g, hg⟩
    · exact hx
    · exact absurd hg (hr g)

/-! ## 4. Countermodels and fixtures -/

/-- One instance admission on a `wf` regime with three data and one unary form separates two
collapsed pairs at once. -/
theorem one_inst_moves_two_pairs :
    wf ⟨3, [1], [], [], []⟩ ∧ collapsed ⟨3, [1], [], [], []⟩ 0 1 ∧
      collapsed ⟨3, [1], [], [], []⟩ 0 2 ∧
      stepRung ⟨3, [1], [], [], []⟩ (.admitInst 0 [0]) = some ⟨3, [1], [(0, [0])], [], []⟩ ∧
      separable ⟨3, [1], [(0, [0])], [], []⟩ 0 1 ∧
      separable ⟨3, [1], [(0, [0])], [], []⟩ 0 2 :=
  ⟨by decide, fun c _ => collapsedRung_of_no_insts _ rfl 0 1 c,
    fun c _ => collapsedRung_of_no_insts _ rfl 0 2 c, by decide,
    ⟨⟨0, [none]⟩, by decide, by decide⟩, ⟨⟨0, [none]⟩, by decide, by decide⟩⟩

/-- One instance admission on a `wf` regime separates one collapsed pair and collapses one
separable pair. -/
theorem response_collapses_a_pair :
    wf ⟨3, [1], [(0, [2])], [], []⟩ ∧ collapsed ⟨3, [1], [(0, [2])], [], []⟩ 0 1 ∧
      separable ⟨3, [1], [(0, [2])], [], []⟩ 0 2 ∧
      stepRung ⟨3, [1], [(0, [2])], [], []⟩ (.admitInst 0 [0]) =
        some ⟨3, [1], [(0, [2]), (0, [0])], [], []⟩ ∧
      separable ⟨3, [1], [(0, [2]), (0, [0])], [], []⟩ 0 1 ∧
      collapsed ⟨3, [1], [(0, [2]), (0, [0])], [], []⟩ 0 2 := by
  refine ⟨by decide, ?_, ⟨⟨0, [none]⟩, by decide, by decide⟩, by decide,
    ⟨⟨0, [none]⟩, by decide, by decide⟩, ?_⟩
  · intro c hc
    rw [ctx_of_single_unary rfl hc]
    exact iff_of_false (by decide) (by decide)
  · intro c hc
    rw [ctx_of_single_unary rfl hc]
    exact iff_of_true (by decide) (by decide)

/-- The main result applied to the history of `one_inst_moves_two_pairs`: the instance
admission it finds mentions the datum `0`. -/
theorem separation_instance :
    ∃ f args, RungEvent.admitInst f args ∈ [RungEvent.admitInst 0 [0]] ∧
      (0 ∈ args ∨ 1 ∈ args) := by
  obtain ⟨hw, hc, _, hstep, hs, _⟩ := one_inst_moves_two_pairs
  exact separation_needs_mention [RungEvent.admitInst 0 [0]] hw
    (by simp only [replayRung, List.foldlM]; rw [hstep]; rfl) hc hs

/-- A base that is not `wf`: its one instance names the datum `2`, which is not yet admitted. -/
def strayBase : RungRegime := ⟨2, [2], [(0, [0, 2])], [], []⟩

/-- The regime after admitting a datum to `strayBase`. -/
def strayAfter : RungRegime := ⟨3, [2], [(0, [0, 2])], [], []⟩

/-- A slot admissible below `n` reads below `n` once the hole is filled by a datum below `n`. -/
theorem getD_lt {n x : Nat} {s : Option Nat} (hs : slotOk n s) (hx : x < n) : s.getD x < n := by
  cases s with
  | none => exact hx
  | some y => exact hs

/-- Negative fixture for the `wf` hypothesis of `separation_needs_mention`: the base is not
`wf`, the pair `0`, `1` is collapsed on it, the history `[admitDatum]` is accepted and
holds no instance admission, and the pair is separable afterwards. -/
theorem separation_needs_wf :
    ¬ wf strayBase ∧ collapsed strayBase 0 1 ∧
      replayRung [RungEvent.admitDatum] strayBase = some strayAfter ∧
      separable strayAfter 0 1 ∧ ∀ f args, RungEvent.admitInst f args ∉ [RungEvent.admitDatum] := by
  refine ⟨by decide, ?_, rfl, ⟨⟨0, [none, some 2]⟩, by decide, by decide⟩, ?_⟩
  · intro c ⟨hf, hlen, _, hsl⟩
    have no : ∀ x, x < 2 → ¬ derivableRung strayBase (plugCtx c x) := by
      intro x hx hd
      have hf0 : c.form = 0 := by
        have h1 : c.form < 1 := hf
        omega
      have hl : c.slots.length = 2 := by rw [hf0] at hlen; exact hlen
      rcases hd with hd | hd
      · have he : plugCtx c x = (0, [0, 2]) := List.mem_singleton.mp hd
        obtain ⟨form, sl⟩ := c
        match sl, hl, hsl with
        | [a, b], _, hsl =>
          have hb : b.getD x < 2 := getD_lt (hsl b (List.mem_cons_of_mem _ List.mem_cons_self)) hx
          have e2 : [a.getD x, b.getD x] = [0, 2] := (Prod.mk.inj he).2
          have e3 : b.getD x = 2 := (List.cons.inj (List.cons.inj e2).2).1
          omega
      · have h0 : (plugCtx c x).1 ∈ strayBase.rules := hd
        cases h0
    exact iff_of_false (no 0 (by decide)) (no 1 (by decide))
  · intro f args hm
    cases hm with
    | tail _ h => cases h

/-- Negative fixture for the rule clause of `collapse_needs_mention_or_rule`: one rule
admission collapses a separable pair, and the history holds no instance admission. -/
theorem collapse_needs_rule :
    separable ⟨2, [1], [(0, [0])], [], []⟩ 0 1 ∧
      replayRung [RungEvent.admitRuleAll 0] ⟨2, [1], [(0, [0])], [], []⟩ =
        some ⟨2, [1], [(0, [0])], [0], []⟩ ∧
      collapsed ⟨2, [1], [(0, [0])], [0], []⟩ 0 1 ∧
      ∀ f args, RungEvent.admitInst f args ∉ [RungEvent.admitRuleAll 0] := by
  refine ⟨⟨⟨0, [none]⟩, by decide, by decide⟩, rfl, ?_, ?_⟩
  · intro c ⟨hf, _, _, _⟩
    have hf0 : c.form = 0 := by
      have h1 : c.form < 1 := hf
      omega
    have key : ∀ x, derivableRung ⟨2, [1], [(0, [0])], [0], []⟩ (plugCtx c x) :=
      fun x => Or.inr (by show c.form ∈ [0]; rw [hf0]; decide)
    exact iff_of_true (key 0) (key 1)
  · intro f args hm
    cases hm with
    | tail _ h => cases h

end WitnessedDifference.SeparationNeedsMention
