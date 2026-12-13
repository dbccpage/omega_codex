import Aleph.«1.1.0.0.153.RungIso»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/RungRoundCounts.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# History round counts on `RungRegime`: growths, rest rounds, recurrence and naming bounds

Source: legacy repository 19L57G1, revision 217130a61a1c591d42f746f7508ffa27b6f7b03b, files
* `research/second_duration/lean/SecondDuration/Rounds.lean` (`growths`, `rest`, `after`,
  `naming`, `step_parts`, `growths_counted`, `rest_counted`, `after_le_rest`, `naming_step`,
  `naming_bounded`);
* `research/second_duration/lean/SecondDuration/Gaps.lean` (`tail_forced`,
  `pinned_by_requirement`);
* `research/second_class/lean/SecondClass/Rounds.lean` (`changes`, `changes_counted`,
  `replayE_split`, `still_of_no_changes`);
* `research/second_class/lean/SecondClass/Recur.lean` (`no_return_class`,
  `recurrence_is_stutter`, `counts_of_class`, `counts_of_class_genesis`);
* `research/second_class/lean/SecondClass/Counter.lean` (`counts_not_of_class`, read only to
  record that it is not carried, see below).

This module is a Lean 4.33 core-only reconstruction on Omega's carrier,
`WdpBatch9.RungRegime` with `stepRung` and `replayRung`. It imports `RungIso` only (which
re-exports WdpBatch9, WdpBatch10 and WdpBatch11) and reuses `RungIso.Iso`, `RungIso.Clean`,
`RungIso.step_cases`, `RungIso.components_iso`, `RungIso.size_iso`, `RungIso.clean_replay`,
`RungIso.no_return_to_class`, `RungIso.replay_append`, `RungIso.base_regimes_clean`,
`WdpBatch9.insertNew_eq_or_succ`, `WdpBatch11.changingCount`,
`WdpBatch11.growthCountFromState` and `WdpBatch11.restSumFromState`.

Layer: formal distinction. The module states how the rounds of a replayed history split into
growths and rest rounds, what an isomorphism of reached regimes keeps of that split, and a
bound on what a history adds that names late data. It is not a structural obstruction (no
class of constructions is excluded), not an operational specification and not a performed
witnessing.

## Content

1. `tally w b h` sums a step weight `w r r'` over the steps of the history `h` replayed from
   `b`, and stops at the first event `stepRung` refuses. Four weights give the four counts:
   `growths` (the datum count rises), `rest` (the regime changes and the datum count does not
   rise), `changes` (the regime changes), `after t` (a rest round taken while the regime has
   more than `t` data). The legacy writes four separate recursions; one recursion with a
   weight is used here, and `tally_cons`, `tally_append` are stated once for every weight.
2. `step_kinds`: an accepted event is a stutter, a growth adding one element, or a rest round
   adding one element, with the value of every weight in each case.
3. `growths_counted`, `rest_counted`, `growths_rest_from_regimes`: for a replayed history the
   datum count reached is the base's plus the growths, and the element count is the base's
   plus the growths plus the rest rounds. `growths_rest_from_regimes` names the two counts as
   `WdpBatch11.growthCountFromState` and `restSumFromState` of the base and the regime reached,
   in place of the legacy `growths_given_base` and `rest_given_base` (which state only that
   some function of base and regime exists). `changes_eq_growths_add_rest` (no replay
   hypothesis) and `elems_eq_base_add_changes` (a helper: the unsplit law
   `rungElems r = rungElems b + changes b h`, derived here from the split) are helpers;
   the module that owns the unsplit law and its non-definability countermodels is
   `WitnessedDifference.RungSuccessionCount`.
   `changingCount_eq_changes` identifies `changes` with `WdpBatch11.changingCount`.
4. `tally_append` (stated for every weight) gives the counts of a concatenated history as the
   counts of the first part plus those of the second part from the regime the first part
   reaches; the replay of a concatenation is `RungIso.replay_append`, cited.
   `still_of_no_changes`: a replayed history with `changes` zero reaches its base.
5. On a `Clean` base (`RungIso.Clean`): `no_return_class` (after a changing first event no
   regime reached later is `Iso` to the base), `recurrence_is_stutter` (a regime reached after
   the whole history that is `Iso` to one reached after a prefix equals it, and the remainder
   changes nothing), `counts_of_class` and `counts_of_class_genesis` (two histories from one
   clean base reaching `Iso` regimes have one `changes`, one `growths` and one `rest`).
   These three are the legacy form. Their element-count step goes through
   `RungIso.no_return_to_class`, `RungIso.components_iso` and `RungIso.size_iso` (and, below
   them, `WdpBatch11.size_iso`); the split counts, the changing-first-event form and the
   equality of regimes with `changes` zero are new here. The last section states the same
   three results for every base, with no `Clean` hypothesis (`counts_of_class_noclean`,
   `recurrence_noclean`, `no_return_noclean`), through an extension relation `Ext` (a
   replayed history appends duplicate-free, base-disjoint, in-range entries) and
   `elems_iso_of_reach` (regimes reached from one base and related by `Iso` have one element
   count). `Clean` is therefore not needed for these statements; the `Clean` versions are kept
   unchanged as the legacy form.
6. `naming t r` counts the instances with an argument at or above `t` plus the requirements
   whose second datum is at or above `t`. `naming_step`, `after_le_rest`, `naming_bounded`:
   a replayed history leaves `naming t` at most the base's value plus `after t b h`. No
   well-formedness hypothesis on the base. `tail_forced`: if the base names nothing at or
   above `t` and the regime reached names exactly as many as the history has rest rounds, then
   every rest round is taken while the regime has more than `t` data. `pinned_by_requirement`:
   every history from `genesisRegime` that reaches `baseR2L` (two data, one requirement
   `(0, 1)`) has exactly one rest round, taken while the regime has more than one datum, that
   is, after the second growth.
7. Fixtures: `split_fixture`, `pinned_fixture`, `naming_bound_attained`, `no_return_instance`,
   `recurrence_instance`, `recurrence_applies`, `counts_of_class_instance`,
   `counts_of_class_applies` (each main theorem applies to a concrete instance), and the
   negative fixtures below.

## Admissions, by name

* `S0_lean_core_host`: Lean 4.33 core as host logic.
* `M2_indexed_context_family`: the isomorphism `RungIso.Iso` and `Clean` read regimes through
  the context family of `RungIso`.
* `M3_step_history_dynamics`: `stepRung` and `replayRung` index regimes by event histories.
* Chosen reading of a round: a round is an event after which the regime differs (the CHANGING
  reading of WdpBatch11). A growth is a round after which the datum count differs; a rest
  round is a round that is not a growth. This is a chosen reading, not a derived one.
* Chosen carrier: `RungRegime`, data as a count, components as `List`.
* Chosen readout of naming: an instance names a datum if it is an argument, a requirement if
  it is the second component of the pair; `t` is a supplied threshold.
* Supplied `Iso`: the isomorphism datum is supplied to `no_return_class`,
  `recurrence_is_stutter` and `counts_of_class`; no theorem constructs one.
* `Clean` base: supplied hypothesis of the three legacy-form `Iso` theorems; the `_noclean`
  versions carry no such hypothesis.
* `DecidableEq RungRegime` (derived in WdpBatch9): deciding whether a step changes the regime.

## Negative fixtures

* `split_fixture` also states that `rungElems` of the regime reached differs from the base's
  plus the growths (history `[admitDatum, admitForm 1, admitDatum]`): the rest term of
  `rest_counted` is needed.
* `tail_needs_empty_base_naming`: a base that already names a datum, a history whose only
  round is a rest round taken while the datum count does not exceed `t`: `naming t r` equals
  the number of rest rounds, yet `after t b h` is smaller; the hypothesis
  `naming t b = 0` of `tail_forced` is needed.
* `no_return_needs_change`: a stutter step from `baseR2L` with an `Iso` of the regime to
  itself; the hypothesis `b' ≠ b` of `no_return_class` is needed.

## Differences from the source, and what is not carried

* Restated: four recursions become one `tally` with four weights; `growths_given_base` and
  `rest_given_base` become `growths_rest_from_regimes` with the explicit functions of
  WdpBatch11; the replay split `replayE_split` is cited as `RungIso.replay_append`.
* New against the source: the `_noclean` versions, `changes_eq_growths_add_rest`, `tally_append`,
  `changingCount_eq_changes`, the fixtures.
* Dropped: `counts_not_of_class` (the two-base countermodel). It repeats
  `WdpBatch11.rung6_succession_element_count_and_countermodels` (same two histories, same
  bases, counts zero and three) and is cited, not restated. It shows that the counts are not
  carried by the class across two bases; the theorems here fix one base.
* Not carried: `during` and the duration-vector statements of `Gaps.lean` other than
  `tail_forced` and `pinned_by_requirement`; which duration vectors a history attains.
* `Clean` is not needed for the three `Iso` statements (see `counts_of_class_noclean`,
  `recurrence_noclean`, `no_return_noclean`); the `Clean` forms are the legacy statements, kept
  unchanged.
* No minimum or lower bound is stated: `naming_bounded` is an upper bound, and
  `pinned_by_requirement` an equality attained on `pinned_fixture`.
* Wave 2 left the exhaustion step-keep theorems uncarried; nothing here uses them.
-/

namespace WitnessedDifference.RungRoundCounts

open WitnessedDifference.WdpBatch9

/-- Sum of the weight `w r r'` over the steps of a history replayed from a base; an event the step refuses ends the sum. -/
def tally (w : RungRegime → RungRegime → Nat) : RungRegime → List RungEvent → Nat
  | _, [] => 0
  | r, e :: es =>
    match stepRung r e with
    | none => 0
    | some r' => w r r' + tally w r' es

/-- Weight of a growth: the datum count differs. -/
def growthW (r r' : RungRegime) : Nat := if r'.data = r.data then 0 else 1
/-- Weight of a rest round: the regime changes and the datum count does not. -/
def restW (r r' : RungRegime) : Nat := if r' ≠ r ∧ r'.data = r.data then 1 else 0
/-- Weight of a round under the CHANGING reading: the regime differs. -/
def changeW (r r' : RungRegime) : Nat := if r' = r then 0 else 1
/-- Weight of a rest round taken while the regime has more than `t` data. -/
def afterW (t : Nat) (r r' : RungRegime) : Nat :=
  if r' ≠ r ∧ r'.data = r.data ∧ t < r.data then 1 else 0

/-- Number of growths of a history replayed from a base. -/
def growths (b : RungRegime) (h : List RungEvent) : Nat := tally growthW b h
/-- Number of rest rounds of a history replayed from a base. -/
def rest (b : RungRegime) (h : List RungEvent) : Nat := tally restW b h
/-- Number of changing rounds of a history replayed from a base. -/
def changes (b : RungRegime) (h : List RungEvent) : Nat := tally changeW b h
/-- Number of rest rounds taken while the regime has more than `t` data. -/
def after (t : Nat) (b : RungRegime) (h : List RungEvent) : Nat := tally (afterW t) b h

/-- Unfolding of `tally` over an accepted first event. -/
theorem tally_cons (w : RungRegime → RungRegime → Nat) {b b' : RungRegime} {e : RungEvent}
    {es : List RungEvent} (hs : stepRung b e = some b') :
    tally w b (e :: es) = w b b' + tally w b' es := by
  simp only [tally, hs]

/-- Unfolding of `tally` over a refused first event. -/
theorem tally_cons_none (w : RungRegime → RungRegime → Nat) {b : RungRegime} {e : RungEvent}
    {es : List RungEvent} (hs : stepRung b e = none) :
    tally w b (e :: es) = 0 := by
  simp only [tally, hs]

/-- Replay over an accepted first event. -/
theorem replay_cons_some {b b' : RungRegime} {e : RungEvent} (es : List RungEvent)
    (hs : stepRung b e = some b') : replayRung (e :: es) b = replayRung es b' := by
  show (e :: es).foldlM stepRung b = es.foldlM stepRung b'
  simp only [List.foldlM_cons, hs]
  rfl

/-- Replay over a refused first event is `none`. -/
theorem replay_cons_none {b : RungRegime} {e : RungEvent} (es : List RungEvent)
    (hs : stepRung b e = none) : replayRung (e :: es) b = none := by
  show (e :: es).foldlM stepRung b = none
  simp only [List.foldlM_cons, hs]
  rfl

/-- An accepted event keeps the regime, or raises the datum count and the element count by one, or raises only the element count by one. -/
theorem step_parts {r r' : RungRegime} {e : RungEvent} (h : stepRung r e = some r') :
    r' = r ∨ (r'.data = r.data + 1 ∧ rungElems r' = rungElems r + 1) ∨
      (r'.data = r.data ∧ rungElems r' = rungElems r + 1) := by
  rcases WitnessedDifference.RungIso.step_cases h with
    ⟨_, _, hr⟩ | ⟨_, hr⟩ | ⟨_, _, _, hr⟩ | ⟨f, args, _, _, hr⟩ | ⟨f, _, _, hr⟩ | ⟨i, j, _, _, hr⟩
  · exact Or.inl hr
  · subst hr
    exact Or.inr (Or.inl ⟨rfl, by simp only [rungElems]; omega⟩)
  · subst hr
    exact Or.inr (Or.inr ⟨rfl, by
      simp only [rungElems, List.length_append, List.length_singleton]; omega⟩)
  · subst hr
    rcases insertNew_eq_or_succ r.insts (f, args) with hk | hk
    · exact Or.inl (by rw [hk])
    · exact Or.inr (Or.inr ⟨rfl, by simp only [rungElems, hk]; omega⟩)
  · subst hr
    rcases insertNew_eq_or_succ r.rules f with hk | hk
    · exact Or.inl (by rw [hk])
    · exact Or.inr (Or.inr ⟨rfl, by simp only [rungElems, hk]; omega⟩)
  · subst hr
    rcases insertNew_eq_or_succ r.reqs (i, j) with hk | hk
    · exact Or.inl (by rw [hk])
    · exact Or.inr (Or.inr ⟨rfl, by simp only [rungElems, hk]; omega⟩)

/-- The three kinds of accepted event with the value of every weight in each kind. -/
theorem step_kinds {r r' : RungRegime} {e : RungEvent} (h : stepRung r e = some r') :
    (r' = r ∧ growthW r r' = 0 ∧ restW r r' = 0 ∧ changeW r r' = 0 ∧
      ∀ t, afterW t r r' = 0) ∨
    (r'.data = r.data + 1 ∧ rungElems r' = rungElems r + 1 ∧ growthW r r' = 1 ∧
      restW r r' = 0 ∧ changeW r r' = 1 ∧ ∀ t, afterW t r r' = 0) ∨
    (r'.data = r.data ∧ rungElems r' = rungElems r + 1 ∧ growthW r r' = 0 ∧
      restW r r' = 1 ∧ changeW r r' = 1 ∧
      ∀ t, afterW t r r' = if t < r.data then 1 else 0) := by
  rcases step_parts h with heq | ⟨hd, hs⟩ | ⟨hd, hs⟩
  · have hd : r'.data = r.data := by rw [heq]
    refine Or.inl ⟨heq, if_pos hd, ?_, if_pos heq, fun t => ?_⟩
    · exact if_neg (fun hc => hc.1 heq)
    · exact if_neg (fun hc => hc.1 heq)
  · have hne : r' ≠ r := fun hc => by rw [hc] at hs; omega
    have hdn : r'.data ≠ r.data := by omega
    refine Or.inr (Or.inl ⟨hd, hs, if_neg hdn, if_neg (fun hc => hdn hc.2), if_neg hne,
      fun t => if_neg (fun hc => hdn hc.2.1)⟩)
  · have hne : r' ≠ r := fun hc => by rw [hc] at hs; omega
    refine Or.inr (Or.inr ⟨hd, hs, if_pos hd, if_pos ⟨hne, hd⟩, if_neg hne, fun t => ?_⟩)
    unfold afterW
    cases Nat.lt_or_ge t r.data with
    | inl ht => rw [if_pos ⟨hne, hd, ht⟩, if_pos ht]
    | inr ht =>
      rw [if_neg (fun hc => absurd hc.2.2 (Nat.not_lt.mpr ht)), if_neg (Nat.not_lt.mpr ht)]

/-- The datum count reached is the base's plus the growths. -/
theorem growths_counted (h : List RungEvent) :
    ∀ b r : RungRegime, replayRung h b = some r → r.data = b.data + growths b h := by
  induction h with
  | nil =>
    intro b r hr
    have e : b = r := Option.some.inj hr
    subst e
    rfl
  | cons e es ih =>
    intro b r hr
    cases hs : stepRung b e with
    | none => rw [replay_cons_none es hs] at hr; cases hr
    | some b' =>
      rw [replay_cons_some es hs] at hr
      have hrec := ih b' r hr
      have hg : growths b (e :: es) = growthW b b' + growths b' es := tally_cons _ hs
      rw [hg]
      rcases step_kinds hs with ⟨heq, h1, _⟩ | ⟨hd, _, h1, _⟩ | ⟨hd, _, h1, _⟩
      · have hd : b'.data = b.data := by rw [heq]
        omega
      · omega
      · omega

/-- The element count reached is the base's plus the growths plus the rest rounds. -/
theorem rest_counted (h : List RungEvent) :
    ∀ b r : RungRegime, replayRung h b = some r →
      rungElems r = rungElems b + growths b h + rest b h := by
  induction h with
  | nil =>
    intro b r hr
    have e : b = r := Option.some.inj hr
    subst e
    rfl
  | cons e es ih =>
    intro b r hr
    cases hs : stepRung b e with
    | none => rw [replay_cons_none es hs] at hr; cases hr
    | some b' =>
      rw [replay_cons_some es hs] at hr
      have hrec := ih b' r hr
      have hg : growths b (e :: es) = growthW b b' + growths b' es := tally_cons _ hs
      have hq : rest b (e :: es) = restW b b' + rest b' es := tally_cons _ hs
      rw [hg, hq]
      rcases step_kinds hs with ⟨heq, h1, h2, _⟩ | ⟨_, hd, h1, h2, _⟩ | ⟨_, hd, h1, h2, _⟩
      · have hd : rungElems b' = rungElems b := by rw [heq]
        omega
      · omega
      · omega

/-- Helper: every changing round is a growth or a rest round, for every history. -/
theorem changes_eq_growths_add_rest (h : List RungEvent) :
    ∀ b : RungRegime, changes b h = growths b h + rest b h := by
  induction h with
  | nil => intro b; rfl
  | cons e es ih =>
    intro b
    cases hs : stepRung b e with
    | none =>
      have h0 := tally_cons_none changeW (es := es) hs
      have h1 := tally_cons_none growthW (es := es) hs
      have h2 := tally_cons_none restW (es := es) hs
      show tally changeW b (e :: es) = tally growthW b (e :: es) + tally restW b (e :: es)
      omega
    | some b' =>
      have h0 : changes b (e :: es) = changeW b b' + changes b' es := tally_cons _ hs
      have h1 : growths b (e :: es) = growthW b b' + growths b' es := tally_cons _ hs
      have h2 : rest b (e :: es) = restW b b' + rest b' es := tally_cons _ hs
      have hi := ih b'
      rw [h0, h1, h2]
      rcases step_kinds hs with ⟨_, a1, a2, a3, _⟩ | ⟨_, _, a1, a2, a3, _⟩ | ⟨_, _, a1, a2, a3, _⟩ <;>
        omega

/-- Helper: the unsplit law, derived from the split (the headline law of `RungSuccessionCount`). -/
theorem elems_eq_base_add_changes (h : List RungEvent) {b r : RungRegime}
    (hr : replayRung h b = some r) : rungElems r = rungElems b + changes b h := by
  have h1 := rest_counted h b r hr
  have h2 := changes_eq_growths_add_rest h b
  omega

/-- The sum over a concatenation is the sum over the first part plus the sum over the second part from the regime the first part reaches. -/
theorem tally_append (w : RungRegime → RungRegime → Nat) (h₁ h₂ : List RungEvent) :
    ∀ b m : RungRegime, replayRung h₁ b = some m →
      tally w b (h₁ ++ h₂) = tally w b h₁ + tally w m h₂ := by
  induction h₁ with
  | nil =>
    intro b m hm
    have e : b = m := Option.some.inj hm
    subst e
    show tally w b h₂ = 0 + tally w b h₂
    omega
  | cons e es ih =>
    intro b m hm
    cases hs : stepRung b e with
    | none => rw [replay_cons_none es hs] at hm; cases hm
    | some b' =>
      rw [replay_cons_some es hs] at hm
      have hi := ih b' m hm
      have e1 : tally w b ((e :: es) ++ h₂) = w b b' + tally w b' (es ++ h₂) :=
        tally_cons w hs
      have e2 : tally w b (e :: es) = w b b' + tally w b' es := tally_cons w hs
      rw [e1, e2, hi]
      omega

/-- A replayed history with no changing round reaches its base. -/
theorem still_of_no_changes (h : List RungEvent) :
    ∀ b r : RungRegime, replayRung h b = some r → changes b h = 0 → r = b := by
  induction h with
  | nil =>
    intro b r hr _
    exact (Option.some.inj hr).symm
  | cons e es ih =>
    intro b r hr hz
    cases hs : stepRung b e with
    | none => rw [replay_cons_none es hs] at hr; cases hr
    | some b' =>
      rw [replay_cons_some es hs] at hr
      have h0 : changes b (e :: es) = changeW b b' + changes b' es := tally_cons _ hs
      rw [h0] at hz
      cases Decidable.em (b' = b) with
      | inl hb =>
        have hz' : changes b' es = 0 := by
          have : changeW b b' = 0 := if_pos hb
          omega
        rw [ih b' r hr hz', hb]
      | inr hb =>
        have : changeW b b' = 1 := if_neg hb
        omega

/-- Growths and rest rounds are the WdpBatch11 functions of the base and the regime reached. -/
theorem growths_rest_from_regimes (h : List RungEvent) {b r : RungRegime}
    (hr : replayRung h b = some r) :
    growths b h = WitnessedDifference.WdpBatch11.growthCountFromState b r ∧
      rest b h = WitnessedDifference.WdpBatch11.restSumFromState b r := by
  have h1 := growths_counted h b r hr
  have h2 := rest_counted h b r hr
  simp only [WitnessedDifference.WdpBatch11.growthCountFromState,
    WitnessedDifference.WdpBatch11.restSumFromState]
  exact ⟨by omega, by omega⟩

/-- WdpBatch11's `changingCount` is `changes` on a replayable history and `none` otherwise. -/
theorem changingCount_eq_changes (base : RungRegime) (h : List RungEvent) :
    WitnessedDifference.WdpBatch11.changingCount base h =
      (replayRung h base).map (fun _ => changes base h) := by
  have key : ∀ (h : List RungEvent) (b : RungRegime) (n : Nat),
      (h.foldlM (fun (acc : RungRegime × Nat) e =>
        match stepRung acc.1 e with
        | some r' => some (r', if r' == acc.1 then acc.2 else acc.2 + 1)
        | none => none) (b, n)) =
        (replayRung h b).map (fun r => (r, n + changes b h)) := by
    intro h
    induction h with
    | nil => intro b n; rfl
    | cons e es ih =>
      intro b n
      cases hs : stepRung b e with
      | none =>
        rw [replay_cons_none es hs]
        simp only [List.foldlM_cons, hs]
        rfl
      | some b' =>
        rw [replay_cons_some es hs]
        simp only [List.foldlM_cons, hs]
        have h0 : changes b (e :: es) = changeW b b' + changes b' es := tally_cons _ hs
        show List.foldlM _ (b', if (b' == b) = true then n else n + 1) es = _
        rw [ih b' _, h0]
        cases Decidable.em (b' = b) with
        | inl hb =>
          have c : changeW b b' = 0 := if_pos hb
          have q : (b' == b) = true := beq_iff_eq.mpr hb
          simp only [q, if_true, c]
          congr 1
          funext r
          rw [Nat.zero_add]
        | inr hb =>
          have c : changeW b b' = 1 := if_neg hb
          have q : (b' == b) = false := beq_false_of_ne hb
          simp only [q, c, Bool.false_eq_true, if_false]
          congr 1
          funext r
          rw [Nat.add_assoc, Nat.add_comm 1 (changes b' es)]
  unfold WitnessedDifference.WdpBatch11.changingCount
  have k := congrArg (Option.map Prod.snd) (key h base 0)
  rw [Option.map_map] at k
  refine Eq.trans k ?_
  congr 1
  funext r
  exact Nat.zero_add _


/-- From a clean base, after a changing first event no regime reached later is `Iso` to the base. -/
theorem no_return_class {b b' r : RungRegime} {e : RungEvent} {h : List RungEvent}
    (hb : WitnessedDifference.RungIso.Clean b) (hs : stepRung b e = some b')
    (hch : b' ≠ b) (hr : replayRung h b' = some r)
    (σ : WitnessedDifference.RungIso.Iso r b) : False := by
  have h1 : replayRung [e] b = some b' := by
    rw [replay_cons_some [] hs]
    rfl
  have h2 := WitnessedDifference.RungIso.no_return_to_class [e] h hb h1 hr σ
  rcases step_kinds hs with ⟨heq, _⟩ | ⟨_, hd, _⟩ | ⟨_, hd, _⟩
  · exact hch heq
  · omega
  · omega

/-- From a clean base, a regime reached after the whole history that is `Iso` to the one reached after a prefix equals it, and the remainder changes nothing. -/
theorem recurrence_is_stutter (h₁ h₂ : List RungEvent) {b r₁ r₂ : RungRegime}
    (hb : WitnessedDifference.RungIso.Clean b) (hr₁ : replayRung h₁ b = some r₁)
    (hr₂ : replayRung (h₁ ++ h₂) b = some r₂)
    (σ : WitnessedDifference.RungIso.Iso r₂ r₁) :
    r₂ = r₁ ∧ changes r₁ h₂ = 0 := by
  rw [WitnessedDifference.RungIso.replay_append, hr₁] at hr₂
  have h2 : replayRung h₂ r₁ = some r₂ := hr₂
  have hc₁ := WitnessedDifference.RungIso.clean_replay h₁ hb hr₁
  have hc₂ := WitnessedDifference.RungIso.clean_replay h₂ hc₁ h2
  have hsz := WitnessedDifference.RungIso.size_iso hc₂ hc₁ σ
  have hcount := elems_eq_base_add_changes h₂ h2
  have hz : changes r₁ h₂ = 0 := by omega
  exact ⟨still_of_no_changes h₂ r₁ r₂ h2 hz, hz⟩

/-- From one clean base, histories reaching `Iso` regimes share `changes`, `growths` and `rest`. -/
theorem counts_of_class {b r r' : RungRegime} {h h' : List RungEvent}
    (hb : WitnessedDifference.RungIso.Clean b)
    (hr : replayRung h b = some r) (hr' : replayRung h' b = some r')
    (σ : WitnessedDifference.RungIso.Iso r r') :
    changes b h = changes b h' ∧ growths b h = growths b h' ∧ rest b h = rest b h' := by
  have hc := WitnessedDifference.RungIso.clean_replay h hb hr
  have hc' := WitnessedDifference.RungIso.clean_replay h' hb hr'
  have hcomp := WitnessedDifference.RungIso.components_iso hc hc' σ
  have hsz := WitnessedDifference.RungIso.size_iso hc hc' σ
  have g1 := growths_counted h b r hr
  have g2 := growths_counted h' b r' hr'
  have s1 := rest_counted h b r hr
  have s2 := rest_counted h' b r' hr'
  have c1 := changes_eq_growths_add_rest h b
  have c2 := changes_eq_growths_add_rest h' b
  have hd : r.data = r'.data := hcomp.1
  have hg : growths b h = growths b h' := by omega
  have hq : rest b h = rest b h' := by omega
  exact ⟨by omega, hg, hq⟩

/-- `counts_of_class` from `genesisRegime`. -/
theorem counts_of_class_genesis {r r' : RungRegime} {h h' : List RungEvent}
    (hr : replayRung h genesisRegime = some r) (hr' : replayRung h' genesisRegime = some r')
    (σ : WitnessedDifference.RungIso.Iso r r') :
    changes genesisRegime h = changes genesisRegime h' ∧
      growths genesisRegime h = growths genesisRegime h' ∧
      rest genesisRegime h = rest genesisRegime h' :=
  counts_of_class WitnessedDifference.RungIso.base_regimes_clean.1 hr hr' σ


/-- An instance has an argument at or above `t`. -/
def namesAtOrAbove (t : Nat) (p : Nat × List Nat) : Bool :=
  p.2.any (fun x => decide (t ≤ x))

/-- Instances of a regime with an argument at or above `t`. -/
def namingInsts (t : Nat) (r : RungRegime) : Nat :=
  (r.insts.filter (namesAtOrAbove t)).length

/-- Requirements of a regime whose second datum is at or above `t`. -/
def namingReqs (t : Nat) (r : RungRegime) : Nat :=
  (r.reqs.filter (fun q => decide (t ≤ q.2))).length

/-- Instances and requirements naming a datum at or above `t`. -/
def naming (t : Nat) (r : RungRegime) : Nat :=
  namingInsts t r + namingReqs t r

/-- Appending one entry raises a filtered length by the indicator of that entry. -/
theorem filter_length_snoc {α : Type} (p : α → Bool) (l : List α) (a : α) :
    ((l ++ [a]).filter p).length = (l.filter p).length + (if p a = true then 1 else 0) := by
  rw [List.filter_append, List.length_append]
  cases hp : p a with
  | false => simp [List.filter, hp]
  | true => simp [List.filter, hp]

/-- Appending an instance raises `naming` by the indicator that it names `t` or later. -/
theorem naming_snoc_inst (t : Nat) (r : RungRegime) (a : Nat × List Nat) :
    naming t { r with insts := r.insts ++ [a] } =
      naming t r + (if namesAtOrAbove t a = true then 1 else 0) := by
  unfold naming namingInsts namingReqs
  dsimp only
  rw [filter_length_snoc]
  omega

/-- Appending a requirement raises `naming` by the indicator that it names `t` or later. -/
theorem naming_snoc_req (t : Nat) (r : RungRegime) (q : Nat × Nat) :
    naming t { r with reqs := r.reqs ++ [q] } =
      naming t r + (if decide (t ≤ q.2) = true then 1 else 0) := by
  unfold naming namingInsts namingReqs
  dsimp only
  rw [filter_length_snoc]
  omega

/-- One accepted event raises `naming t` only by a rest round taken while the regime has more than `t` data. -/
theorem naming_step (t : Nat) {r r' : RungRegime} {e : RungEvent}
    (h : stepRung r e = some r') : naming t r' ≤ naming t r + afterW t r r' := by
  rcases WitnessedDifference.RungIso.step_cases h with
    ⟨_, _, hr⟩ | ⟨_, hr⟩ | ⟨_, _, _, hr⟩ | ⟨f, args, _, hg, hr⟩ | ⟨f, _, _, hr⟩ |
      ⟨i, j, _, hg, hr⟩
  · subst hr; exact Nat.le_add_right _ _
  · subst hr; exact Nat.le_add_right _ _
  · subst hr; exact Nat.le_add_right _ _
  · subst hr
    cases Decidable.em ((f, args) ∈ r.insts) with
    | inl hm =>
      have e1 : insertNew r.insts (f, args) = r.insts := if_pos hm
      have e2 : ({ r with insts := insertNew r.insts (f, args) } : RungRegime) = r := by
        rw [e1]
      rw [e2]; exact Nat.le_add_right _ _
    | inr hm =>
      have e1 : insertNew r.insts (f, args) = r.insts ++ [(f, args)] := if_neg hm
      rw [e1, naming_snoc_inst]
      cases hp : namesAtOrAbove t (f, args) with
      | false => exact Nat.le_add_right _ _
      | true =>
        have hlt : t < r.data := by
          obtain ⟨x, hx, htx⟩ := List.any_eq_true.mp hp
          have h1 := hg.2.2 x hx
          have h2 : t ≤ x := of_decide_eq_true htx
          omega
        have hne : ({ r with insts := r.insts ++ [(f, args)] } : RungRegime) ≠ r := by
          intro hc
          have hl := congrArg (fun q : RungRegime => q.insts.length) hc
          simp only [List.length_append, List.length_singleton] at hl
          omega
        have ha : afterW t r { r with insts := r.insts ++ [(f, args)] } = 1 :=
          if_pos ⟨hne, rfl, hlt⟩
        rw [ha]
        exact Nat.le_refl _
  · subst hr; exact Nat.le_add_right _ _
  · subst hr
    cases Decidable.em ((i, j) ∈ r.reqs) with
    | inl hm =>
      have e1 : insertNew r.reqs (i, j) = r.reqs := if_pos hm
      have e2 : ({ r with reqs := insertNew r.reqs (i, j) } : RungRegime) = r := by
        rw [e1]
      rw [e2]; exact Nat.le_add_right _ _
    | inr hm =>
      have e1 : insertNew r.reqs (i, j) = r.reqs ++ [(i, j)] := if_neg hm
      rw [e1, naming_snoc_req]
      cases hp : decide (t ≤ (i, j).2) with
      | false => exact Nat.le_add_right _ _
      | true =>
        have hlt : t < r.data := by
          have h2 : t ≤ j := of_decide_eq_true hp
          have h1 := hg.2
          omega
        have hne : ({ r with reqs := r.reqs ++ [(i, j)] } : RungRegime) ≠ r := by
          intro hc
          have hl := congrArg (fun q : RungRegime => q.reqs.length) hc
          simp only [List.length_append, List.length_singleton] at hl
          omega
        have ha : afterW t r { r with reqs := r.reqs ++ [(i, j)] } = 1 :=
          if_pos ⟨hne, rfl, hlt⟩
        rw [ha]
        exact Nat.le_refl _

/-- Rest rounds taken after `t` are among the rest rounds, for every history. -/
theorem after_le_rest (t : Nat) (h : List RungEvent) :
    ∀ b : RungRegime, after t b h ≤ rest b h := by
  induction h with
  | nil => intro b; exact Nat.le_refl 0
  | cons e es ih =>
    intro b
    cases hs : stepRung b e with
    | none =>
      have h1 := tally_cons_none (afterW t) (es := es) hs
      have h2 := tally_cons_none restW (es := es) hs
      show tally (afterW t) b (e :: es) ≤ tally restW b (e :: es)
      omega
    | some b' =>
      have h1 : after t b (e :: es) = afterW t b b' + after t b' es := tally_cons _ hs
      have h2 : rest b (e :: es) = restW b b' + rest b' es := tally_cons _ hs
      have hi := ih b'
      rw [h1, h2]
      rcases step_kinds hs with ⟨_, _, a2, _, a4⟩ | ⟨_, _, _, a2, _, a4⟩ |
        ⟨_, _, _, a2, _, a4⟩
      · rw [a4 t, a2]; omega
      · rw [a4 t, a2]; omega
      · rw [a4 t, a2]
        cases Nat.lt_or_ge t b.data with
        | inl ht => rw [if_pos ht]; omega
        | inr ht => rw [if_neg (Nat.not_lt.mpr ht)]; omega

/-- A replayed history leaves `naming t` at most the base's value plus the rest rounds taken after `t`. -/
theorem naming_bounded (t : Nat) (h : List RungEvent) :
    ∀ b r : RungRegime, replayRung h b = some r → naming t r ≤ naming t b + after t b h := by
  induction h with
  | nil =>
    intro b r hr
    have e : b = r := Option.some.inj hr
    subst e
    exact Nat.le_add_right _ _
  | cons e es ih =>
    intro b r hr
    cases hs : stepRung b e with
    | none => rw [replay_cons_none es hs] at hr; cases hr
    | some b' =>
      rw [replay_cons_some es hs] at hr
      have hrec := ih b' r hr
      have ha : after t b (e :: es) = afterW t b b' + after t b' es := tally_cons _ hs
      have hn := naming_step t hs
      rw [ha]
      omega

/-- With nothing named by the base and as many named as rest rounds, every rest round is taken after `t`. -/
theorem tail_forced {t : Nat} {h : List RungEvent} {b r : RungRegime}
    (hr : replayRung h b = some r) (hb : naming t b = 0) (hn : naming t r = rest b h) :
    after t b h = rest b h := by
  have h1 := naming_bounded t h b r hr
  have h2 := after_le_rest t h b
  omega

/-- Every history from genesis to `baseR2L` has one rest round, taken after the second growth. -/
theorem pinned_by_requirement (h : List RungEvent)
    (hr : replayRung h genesisRegime = some baseR2L) :
    rest genesisRegime h = 1 ∧ after 1 genesisRegime h = 1 := by
  have hg := growths_counted h genesisRegime baseR2L hr
  have hs := rest_counted h genesisRegime baseR2L hr
  have hone : rest genesisRegime h = 1 := by
    have e1 : baseR2L.data = 2 := rfl
    have e2 : genesisRegime.data = 0 := rfl
    have e3 : rungElems baseR2L = 3 := rfl
    have e4 : rungElems genesisRegime = 0 := rfl
    omega
  refine ⟨hone, ?_⟩
  have hn : naming 1 baseR2L = rest genesisRegime h := by
    rw [hone]; decide
  rw [tail_forced hr (by decide) hn, hone]


/-- Two growths around one form admission. -/
def splitHistory : List RungEvent := [.admitDatum, .admitForm 1, .admitDatum]

/-- The split on `splitHistory`; the rest term is needed in `rest_counted`. -/
theorem split_fixture :
    replayRung splitHistory genesisRegime = some ⟨2, [1], [], [], []⟩ ∧
    growths genesisRegime splitHistory = 2 ∧ rest genesisRegime splitHistory = 1 ∧
    changes genesisRegime splitHistory = 3 ∧
    WitnessedDifference.WdpBatch11.changingCount genesisRegime splitHistory = some 3 ∧
    rungElems ⟨2, [1], [], [], []⟩ ≠
      rungElems genesisRegime + growths genesisRegime splitHistory := by
  decide

/-- A history from genesis to `baseR2L`. -/
def pinnedHistoryA : List RungEvent := [.admitDatum, .admitDatum, .impose 0 1]
/-- Another history from genesis to `baseR2L`, with supplies and a repeated requirement. -/
def pinnedHistoryB : List RungEvent :=
  [.supply 4, .admitDatum, .admitDatum, .supply 7, .impose 0 1, .impose 0 1]

/-- Two histories to `baseR2L`, each with one rest round after the second growth. -/
theorem pinned_fixture :
    replayRung pinnedHistoryA genesisRegime = some baseR2L ∧
    replayRung pinnedHistoryB genesisRegime = some baseR2L ∧
    rest genesisRegime pinnedHistoryA = 1 ∧ after 1 genesisRegime pinnedHistoryA = 1 ∧
    rest genesisRegime pinnedHistoryB = 1 ∧ after 1 genesisRegime pinnedHistoryB = 1 ∧
    growths genesisRegime pinnedHistoryB = 2 ∧ changes genesisRegime pinnedHistoryB = 3 := by
  decide

/-- A base that already names datum one. -/
def lateReqBase : RungRegime := ⟨1, [], [], [], [(0, 1)]⟩

/-- Negative fixture: `tail_forced` fails when the base already names a datum at or above `t`. -/
theorem tail_needs_empty_base_naming :
    replayRung [.admitForm 1] lateReqBase = some ⟨1, [1], [], [], [(0, 1)]⟩ ∧
    naming 1 lateReqBase = 1 ∧ naming 1 ⟨1, [1], [], [], [(0, 1)]⟩ = rest lateReqBase [.admitForm 1] ∧
    after 1 lateReqBase [.admitForm 1] ≠ rest lateReqBase [.admitForm 1] := by
  decide

/-- The naming bound is attained on `pinnedHistoryA`. -/
theorem naming_bound_attained :
    naming 1 baseR2L = naming 1 genesisRegime + after 1 genesisRegime pinnedHistoryA ∧
    naming 1 genesisRegime = 0 ∧ after 1 genesisRegime pinnedHistoryA = 1 := by
  decide

/-- `no_return_class` applies: after admitting a datum, a regime with one datum and one form is not `Iso` to genesis. -/
theorem no_return_instance :
    replayRung [.admitForm 1] ⟨1, [], [], [], []⟩ = some ⟨1, [1], [], [], []⟩ ∧
    stepRung genesisRegime .admitDatum = some ⟨1, [], [], [], []⟩ ∧
    ¬ Nonempty (WitnessedDifference.RungIso.Iso ⟨1, [1], [], [], []⟩ genesisRegime) := by
  refine ⟨by decide, by decide, fun ⟨σ⟩ => ?_⟩
  exact no_return_class WitnessedDifference.RungIso.base_regimes_clean.1
    (b' := ⟨1, [], [], [], []⟩) (e := .admitDatum) (h := [.admitForm 1])
    (by decide) (by decide) (by decide) σ

/-- Negative fixture: a stutter step and an `Iso` of the regime to itself; `no_return_class` needs a changing event. -/
theorem no_return_needs_change :
    stepRung baseR2L (.supply 0) = some baseR2L ∧ replayRung [] baseR2L = some baseR2L ∧
    Nonempty (WitnessedDifference.RungIso.Iso baseR2L baseR2L) :=
  ⟨by decide, by decide, ⟨WitnessedDifference.RungIso.Iso.refl baseR2L (by decide)⟩⟩

/-- A history, a continuation that changes nothing, and an `Iso` of the regimes reached. -/
theorem recurrence_instance :
    ∃ r₁ r₂ : RungRegime, replayRung pinnedHistoryA genesisRegime = some r₁ ∧
      replayRung (pinnedHistoryA ++ [.impose 0 1, .supply 2]) genesisRegime = some r₂ ∧
      Nonempty (WitnessedDifference.RungIso.Iso r₂ r₁) ∧ r₂ = r₁ ∧
      changes r₁ [.impose 0 1, .supply 2] = 0 :=
  ⟨baseR2L, baseR2L, by decide, by decide,
    ⟨WitnessedDifference.RungIso.Iso.refl baseR2L (by decide)⟩, rfl, by decide⟩

/-- `recurrence_is_stutter` applied to that instance: the continuation changes nothing. -/
theorem recurrence_applies :
    changes baseR2L [.impose 0 1, .supply 2] = 0 :=
  (recurrence_is_stutter pinnedHistoryA [.impose 0 1, .supply 2]
    WitnessedDifference.RungIso.base_regimes_clean.1 (b := genesisRegime) (r₁ := baseR2L)
    (r₂ := baseR2L) (by decide) (by decide)
    (WitnessedDifference.RungIso.Iso.refl baseR2L (by decide))).2

def swapHistoryA : List RungEvent :=
  [.admitDatum, .admitDatum, .admitDatum, .admitForm 1, .admitInst 0 [0]]
/-- A reordered history from genesis to `RungIso.swapB`. -/
def swapHistoryB : List RungEvent :=
  [.admitForm 1, .admitDatum, .admitDatum, .admitDatum, .admitInst 0 [2]]

/-- Two different histories to two different regimes related by `RungIso.swapIso`, with the counts. -/
theorem counts_of_class_instance :
    replayRung swapHistoryA genesisRegime = some WitnessedDifference.RungIso.swapA ∧
    replayRung swapHistoryB genesisRegime = some WitnessedDifference.RungIso.swapB ∧
    swapHistoryA ≠ swapHistoryB ∧
    growths genesisRegime swapHistoryA = 3 ∧ rest genesisRegime swapHistoryA = 2 ∧
    changes genesisRegime swapHistoryA = 5 ∧ changes genesisRegime swapHistoryB = 5 := by
  decide

/-- `counts_of_class_genesis` applied to those histories. -/
theorem counts_of_class_applies :
    changes genesisRegime swapHistoryA = changes genesisRegime swapHistoryB ∧
      growths genesisRegime swapHistoryA = growths genesisRegime swapHistoryB ∧
      rest genesisRegime swapHistoryA = rest genesisRegime swapHistoryB :=
  counts_of_class_genesis (h := swapHistoryA) (h' := swapHistoryB) (by decide) (by decide)
    WitnessedDifference.RungIso.swapIso

/-! Clean-free versions -/

open WitnessedDifference.RungIso

/-- Every list has a duplicate-free list with the same members. -/
theorem exists_nodup {α : Type} [DecidableEq α] (l : List α) :
    ∃ E : List α, E.Nodup ∧ ∀ x, x ∈ E ↔ x ∈ l := by
  induction l with
  | nil => exact ⟨[], List.nodup_nil, by simp⟩
  | cons a t ih =>
    obtain ⟨E, hE, hm⟩ := ih
    cases Decidable.em (a ∈ t) with
    | inl h =>
      refine ⟨E, hE, fun x => ?_⟩
      rw [hm x, List.mem_cons]
      constructor
      · exact fun hx => Or.inr hx
      · intro hx; cases hx with
        | inl e => rw [e]; exact h
        | inr e => exact e
    | inr h =>
      refine ⟨a :: E, ?_, fun x => ?_⟩
      · rw [List.nodup_cons]; exact ⟨fun ha => h ((hm a).mp ha), hE⟩
      · rw [List.mem_cons, List.mem_cons, hm x]

/-- Two duplicate-free additions to one base, matched by mutually inverse maps on a range predicate, have one length. -/
theorem added_eq_gen {α : Type} [DecidableEq α] (inR : α → Bool) (f g : α → α)
    (b A A' : List α)
    (hA : A.Nodup) (hAb : ∀ x ∈ A, x ∉ b) (hAr : ∀ x ∈ A, inR x = true)
    (hA' : A'.Nodup) (hAb' : ∀ x ∈ A', x ∉ b) (hAr' : ∀ x ∈ A', inR x = true)
    (hf : ∀ x ∈ b ++ A, inR x = true → f x ∈ b ++ A' ∧ inR (f x) = true)
    (hg : ∀ y ∈ b ++ A', inR y = true → g y ∈ b ++ A ∧ inR (g y) = true)
    (hgf : ∀ x, inR x = true → g (f x) = x) (hfg : ∀ y, inR y = true → f (g y) = y) :
    A.length = A'.length := by
  obtain ⟨E, hE, hEm⟩ := exists_nodup (b.filter inR)
  have memE : ∀ x, x ∈ E ↔ x ∈ b ∧ inR x = true := by
    intro x; rw [hEm x, List.mem_filter]
  have nd : (E ++ A).Nodup := by
    rw [List.nodup_append]
    refine ⟨hE, hA, fun x hx y hy hxy => ?_⟩
    have := ((memE x).mp hx).1
    rw [hxy] at this
    exact hAb y hy this
  have nd' : (E ++ A').Nodup := by
    rw [List.nodup_append]
    refine ⟨hE, hA', fun x hx y hy hxy => ?_⟩
    have := ((memE x).mp hx).1
    rw [hxy] at this
    exact hAb' y hy this
  have h1 : (E ++ A).length ≤ (E ++ A').length := by
    refine count_le_of_inv f g (E ++ A) (E ++ A') nd ?_ ?_
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hgf x ((memE x).mp hx).2
      · exact hgf x (hAr x hx)
    · intro x hx
      have hxr : inR x = true ∧ x ∈ b ++ A := by
        rcases List.mem_append.mp hx with hx | hx
        · exact ⟨((memE x).mp hx).2, List.mem_append.mpr (Or.inl ((memE x).mp hx).1)⟩
        · exact ⟨hAr x hx, List.mem_append.mpr (Or.inr hx)⟩
      obtain ⟨hm, hi⟩ := hf x hxr.2 hxr.1
      rcases List.mem_append.mp hm with hm | hm
      · exact List.mem_append.mpr (Or.inl ((memE _).mpr ⟨hm, hi⟩))
      · exact List.mem_append.mpr (Or.inr hm)
  have h2 : (E ++ A').length ≤ (E ++ A).length := by
    refine count_le_of_inv g f (E ++ A') (E ++ A) nd' ?_ ?_
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hfg x ((memE x).mp hx).2
      · exact hfg x (hAr' x hx)
    · intro x hx
      have hxr : inR x = true ∧ x ∈ b ++ A' := by
        rcases List.mem_append.mp hx with hx | hx
        · exact ⟨((memE x).mp hx).2, List.mem_append.mpr (Or.inl ((memE x).mp hx).1)⟩
        · exact ⟨hAr' x hx, List.mem_append.mpr (Or.inr hx)⟩
      obtain ⟨hm, hi⟩ := hg x hxr.2 hxr.1
      rcases List.mem_append.mp hm with hm | hm
      · exact List.mem_append.mpr (Or.inl ((memE _).mpr ⟨hm, hi⟩))
      · exact List.mem_append.mpr (Or.inr hm)
  rw [List.length_append, List.length_append] at h1 h2
  omega

/-- Range predicate on instances. -/
def inI (n d : Nat) (p : Nat × List Nat) : Bool :=
  decide (p.1 < n) && p.2.all (fun x => decide (x < d))
/-- Range predicate on forms. -/
def inF (n : Nat) (f : Nat) : Bool := decide (f < n)
/-- Range predicate on requirements. -/
def inQ (d : Nat) (q : Nat × Nat) : Bool := decide (q.1 ≤ q.2) && decide (q.2 < d)

/-- Range predicate on instances is monotone in the ranges. -/
theorem inI_mono {n n' d d' : Nat} {p : Nat × List Nat} (h : inI n d p = true)
    (hn : n ≤ n') (hd : d ≤ d') : inI n' d' p = true := by
  unfold inI at *
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at *
  exact ⟨by omega, fun x hx => by have := h.2 x hx; omega⟩

/-- Range predicate on forms is monotone in the range. -/
theorem inF_mono {n n' : Nat} {f : Nat} (h : inF n f = true) (hn : n ≤ n') :
    inF n' f = true := by
  unfold inF at *
  simp only [decide_eq_true_eq] at *
  omega

/-- Range predicate on requirements is monotone in the range. -/
theorem inQ_mono {d d' : Nat} {q : Nat × Nat} (h : inQ d q = true) (hd : d ≤ d') :
    inQ d' q = true := by
  unfold inQ at *
  simp only [Bool.and_eq_true, decide_eq_true_eq] at *
  exact ⟨h.1, by omega⟩

/-- `r` extends `b`: counts do not shrink and each list is the base's followed by a duplicate-free addition disjoint from the base's, in range. -/
def Ext (b r : RungRegime) : Prop :=
  b.data ≤ r.data ∧ b.forms.length ≤ r.forms.length ∧
  (∃ A, r.insts = b.insts ++ A ∧ A.Nodup ∧ (∀ x ∈ A, x ∉ b.insts) ∧
      ∀ x ∈ A, inI r.forms.length r.data x = true) ∧
  (∃ A, r.rules = b.rules ++ A ∧ A.Nodup ∧ (∀ x ∈ A, x ∉ b.rules) ∧
      ∀ x ∈ A, inF r.forms.length x = true) ∧
  (∃ A, r.reqs = b.reqs ++ A ∧ A.Nodup ∧ (∀ x ∈ A, x ∉ b.reqs) ∧
      ∀ x ∈ A, inQ r.data x = true)

/-- Extension is reflexive. -/
theorem Ext.refl (b : RungRegime) : Ext b b :=
  ⟨Nat.le_refl _, Nat.le_refl _, ⟨[], by simp, List.nodup_nil, by simp, by simp⟩,
    ⟨[], by simp, List.nodup_nil, by simp, by simp⟩,
    ⟨[], by simp, List.nodup_nil, by simp, by simp⟩⟩

/-- Concatenation of two additions, the second disjoint from base and first, is duplicate-free. -/
theorem nodup_trans {α : Type} (b A1 A2 : List α) (h1 : A1.Nodup) (h2 : A2.Nodup)
    (hb2 : ∀ x ∈ A2, x ∉ b ++ A1) : (A1 ++ A2).Nodup := by
  rw [List.nodup_append]
  refine ⟨h1, h2, fun x hx y hy hxy => ?_⟩
  have := hb2 y hy
  rw [← hxy] at this
  exact this (List.mem_append.mpr (Or.inr hx))

/-- Extension is transitive (choice-free). -/
theorem Ext.trans {b b' r : RungRegime} (h1 : Ext b b') (h2 : Ext b' r) : Ext b r := by
  obtain ⟨d1, f1, ⟨A1, e1, n1, o1, i1⟩, ⟨B1, e1', n1', o1', i1'⟩, ⟨C1, e1'', n1'', o1'', i1''⟩⟩ := h1
  obtain ⟨d2, f2, ⟨A2, e2, n2, o2, i2⟩, ⟨B2, e2', n2', o2', i2'⟩, ⟨C2, e2'', n2'', o2'', i2''⟩⟩ := h2
  refine ⟨Nat.le_trans d1 d2, Nat.le_trans f1 f2, ⟨A1 ++ A2, ?_, ?_, ?_, ?_⟩,
    ⟨B1 ++ B2, ?_, ?_, ?_, ?_⟩, ⟨C1 ++ C2, ?_, ?_, ?_, ?_⟩⟩
  · rw [e2, e1, List.append_assoc]
  · exact nodup_trans b.insts A1 A2 n1 n2 (fun x hx => by rw [← e1]; exact o2 x hx)
  · intro x hx hxb
    rcases List.mem_append.mp hx with hx | hx
    · exact o1 x hx hxb
    · exact o2 x hx (by rw [e1]; exact List.mem_append.mpr (Or.inl hxb))
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact inI_mono (i1 x hx) f2 d2
    · exact i2 x hx
  · rw [e2', e1', List.append_assoc]
  · exact nodup_trans b.rules B1 B2 n1' n2' (fun x hx => by rw [← e1']; exact o2' x hx)
  · intro x hx hxb
    rcases List.mem_append.mp hx with hx | hx
    · exact o1' x hx hxb
    · exact o2' x hx (by rw [e1']; exact List.mem_append.mpr (Or.inl hxb))
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact inF_mono (i1' x hx) f2
    · exact i2' x hx
  · rw [e2'', e1'', List.append_assoc]
  · exact nodup_trans b.reqs C1 C2 n1'' n2'' (fun x hx => by rw [← e1'']; exact o2'' x hx)
  · intro x hx hxb
    rcases List.mem_append.mp hx with hx | hx
    · exact o1'' x hx hxb
    · exact o2'' x hx (by rw [e1'']; exact List.mem_append.mpr (Or.inl hxb))
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact inQ_mono (i1'' x hx) d2
    · exact i2'' x hx

/-- An accepted event extends the regime. -/
theorem Ext.step {r r' : RungRegime} {e : RungEvent} (h : stepRung r e = some r') :
    Ext r r' := by
  rcases step_cases h with
    ⟨_, _, hr⟩ | ⟨_, hr⟩ | ⟨a, _, _, hr⟩ | ⟨f, args, _, hg, hr⟩ | ⟨f, _, hg, hr⟩ |
      ⟨i, j, _, hg, hr⟩
  · subst hr; exact Ext.refl _
  · subst hr
    exact ⟨Nat.le_succ _, Nat.le_refl _, ⟨[], by simp, List.nodup_nil, by simp, by simp⟩,
      ⟨[], by simp, List.nodup_nil, by simp, by simp⟩,
      ⟨[], by simp, List.nodup_nil, by simp, by simp⟩⟩
  · subst hr
    exact ⟨Nat.le_refl _, by simp, ⟨[], by simp, List.nodup_nil, by simp, by simp⟩,
      ⟨[], by simp, List.nodup_nil, by simp, by simp⟩,
      ⟨[], by simp, List.nodup_nil, by simp, by simp⟩⟩
  · subst hr
    refine ⟨Nat.le_refl _, Nat.le_refl _, ?_,
      ⟨[], by simp, List.nodup_nil, by simp, by simp⟩,
      ⟨[], by simp, List.nodup_nil, by simp, by simp⟩⟩
    cases Decidable.em ((f, args) ∈ r.insts) with
    | inl hm =>
      have e1 : insertNew r.insts (f, args) = r.insts := if_pos hm
      exact ⟨[], by simp [e1], List.nodup_nil, by simp, by simp⟩
    | inr hm =>
      have e1 : insertNew r.insts (f, args) = r.insts ++ [(f, args)] := if_neg hm
      refine ⟨[(f, args)], e1, by simp, by simpa using hm, ?_⟩
      intro x hx
      rw [List.mem_singleton] at hx
      subst hx
      unfold inI
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      exact ⟨hg.1, fun x hx => hg.2.2 x hx⟩
  · subst hr
    refine ⟨Nat.le_refl _, Nat.le_refl _,
      ⟨[], by simp, List.nodup_nil, by simp, by simp⟩, ?_,
      ⟨[], by simp, List.nodup_nil, by simp, by simp⟩⟩
    cases Decidable.em (f ∈ r.rules) with
    | inl hm =>
      have e1 : insertNew r.rules f = r.rules := if_pos hm
      exact ⟨[], by simp [e1], List.nodup_nil, by simp, by simp⟩
    | inr hm =>
      have e1 : insertNew r.rules f = r.rules ++ [f] := if_neg hm
      refine ⟨[f], e1, by simp, by simpa using hm, ?_⟩
      intro x hx
      rw [List.mem_singleton] at hx
      subst hx
      unfold inF
      simp only [decide_eq_true_eq]
      exact hg
  · subst hr
    refine ⟨Nat.le_refl _, Nat.le_refl _,
      ⟨[], by simp, List.nodup_nil, by simp, by simp⟩,
      ⟨[], by simp, List.nodup_nil, by simp, by simp⟩, ?_⟩
    cases Decidable.em ((i, j) ∈ r.reqs) with
    | inl hm =>
      have e1 : insertNew r.reqs (i, j) = r.reqs := if_pos hm
      exact ⟨[], by simp [e1], List.nodup_nil, by simp, by simp⟩
    | inr hm =>
      have e1 : insertNew r.reqs (i, j) = r.reqs ++ [(i, j)] := if_neg hm
      refine ⟨[(i, j)], e1, by simp, by simpa using hm, ?_⟩
      intro x hx
      rw [List.mem_singleton] at hx
      subst hx
      unfold inQ
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨Nat.le_of_lt hg.1, hg.2⟩

/-- A replayed history extends its base. -/
theorem Ext.replay (h : List RungEvent) :
    ∀ b r : RungRegime, replayRung h b = some r → Ext b r := by
  induction h with
  | nil =>
    intro b r hr
    have e : b = r := Option.some.inj hr
    subst e
    exact Ext.refl _
  | cons e es ih =>
    intro b r hr
    cases hs : stepRung b e with
    | none => rw [replay_cons_none es hs] at hr; cases hr
    | some b' =>
      rw [replay_cons_some es hs] at hr
      exact Ext.trans (Ext.step hs) (ih b' r hr)

/-- A sorted pair of in-range data has in-range second component. -/
theorem sortPair_in {d : Nat} {p : Nat × Nat} (h1 : p.1 < d) (h2 : p.2 < d) :
    (sortPair p).2 < d := by
  unfold sortPair
  split <;> omega

/-- Regimes reached from one base, with no cleanness hypothesis, related by `Iso` have one element count. -/
theorem elems_iso_of_reach {b r r' : RungRegime} {h h' : List RungEvent}
    (hr : replayRung h b = some r) (hr' : replayRung h' b = some r')
    (σ : Iso r r') : rungElems r = rungElems r' := by
  obtain ⟨_, _, ⟨A1, e1, n1, o1, i1⟩, ⟨B1, e1', n1', o1', i1'⟩, ⟨C1, e1'', n1'', o1'', i1''⟩⟩ :=
    Ext.replay h b r hr
  obtain ⟨_, _, ⟨A2, e2, n2, o2, i2⟩, ⟨B2, e2', n2', o2', i2'⟩, ⟨C2, e2'', n2'', o2'', i2''⟩⟩ :=
    Ext.replay h' b r' hr'
  have hd : r.data = r'.data := iso_data σ
  have hf : r.forms.length = r'.forms.length := iso_forms σ
  -- instances
  have kI : A1.length = A2.length := by
    refine added_eq_gen (inI r.forms.length r.data)
      (fun p => (σ.fmap p.1, p.2.map σ.dmap)) (fun p => (σ.finv p.1, p.2.map σ.dinv))
      b.insts A1 A2 n1 o1 i1 n2 o2 (fun x hx => by
        have := i2 x hx; rw [← hd, ← hf] at this; exact this) ?_ ?_ ?_ ?_
    · intro x hx hin
      rw [← e1] at hx
      refine ⟨by rw [← e2]; exact σ.insts_fwd x hx, ?_⟩
      unfold inI at *
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map] at *
      refine ⟨by rw [hf]; exact σ.fmap_lt _ hin.1, ?_⟩
      rintro y ⟨a, ha, rfl⟩
      rw [hd]; exact σ.dmap_lt a (hin.2 a ha)
    · intro x hx hin
      rw [← e2] at hx
      refine ⟨by rw [← e1]; exact σ.insts_bwd x hx, ?_⟩
      unfold inI at *
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map] at *
      refine ⟨σ.finv_lt _ (by rw [← hf]; exact hin.1), ?_⟩
      rintro y ⟨a, ha, rfl⟩
      exact σ.dinv_lt a (by rw [← hd]; exact hin.2 a ha)
    · intro p hin
      unfold inI at hin
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hin
      show (σ.finv (σ.fmap p.1), (p.2.map σ.dmap).map σ.dinv) = p
      rw [σ.finv_fmap p.1 hin.1,
        map_inv σ.dmap σ.dinv p.2 (fun a ha => σ.dinv_dmap a (hin.2 a ha))]
    · intro p hin
      unfold inI at hin
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hin
      show (σ.fmap (σ.finv p.1), (p.2.map σ.dinv).map σ.dmap) = p
      have h1 : p.1 < r'.forms.length := by rw [← hf]; exact hin.1
      rw [σ.fmap_finv p.1 h1,
        map_inv σ.dinv σ.dmap p.2 (fun a ha => σ.dmap_dinv a (by rw [← hd]; exact hin.2 a ha))]
  -- rules
  have kR : B1.length = B2.length := by
    refine added_eq_gen (inF r.forms.length) σ.fmap σ.finv b.rules B1 B2 n1' o1' i1' n2' o2'
      (fun x hx => by have := i2' x hx; rw [← hf] at this; exact this) ?_ ?_ ?_ ?_
    · intro x hx hin
      rw [← e1'] at hx
      refine ⟨by rw [← e2']; exact σ.rules_fwd x hx, ?_⟩
      unfold inF at *
      simp only [decide_eq_true_eq] at *
      rw [hf]; exact σ.fmap_lt _ hin
    · intro x hx hin
      rw [← e2'] at hx
      refine ⟨by rw [← e1']; exact σ.rules_bwd x hx, ?_⟩
      unfold inF at *
      simp only [decide_eq_true_eq] at *
      exact σ.finv_lt _ (by rw [← hf]; exact hin)
    · intro x hin
      unfold inF at hin; simp only [decide_eq_true_eq] at hin
      exact σ.finv_fmap x hin
    · intro x hin
      unfold inF at hin; simp only [decide_eq_true_eq] at hin
      exact σ.fmap_finv x (by rw [← hf]; exact hin)
  -- requirements
  have kQ : C1.length = C2.length := by
    refine added_eq_gen (inQ r.data)
      (fun q => sortPair (σ.dmap q.1, σ.dmap q.2)) (fun q => sortPair (σ.dinv q.1, σ.dinv q.2))
      b.reqs C1 C2 n1'' o1'' i1'' n2'' o2''
      (fun x hx => by have := i2'' x hx; rw [← hd] at this; exact this) ?_ ?_ ?_ ?_
    · intro x hx hin
      rw [← e1''] at hx
      refine ⟨by rw [← e2'']; exact σ.reqs_fwd x hx, ?_⟩
      unfold inQ at *
      simp only [Bool.and_eq_true, decide_eq_true_eq] at *
      have a1 := σ.dmap_lt x.1 (by omega)
      have a2 := σ.dmap_lt x.2 hin.2
      refine ⟨sortPair_sorted _, ?_⟩
      rw [hd]
      exact sortPair_in a1 a2
    · intro x hx hin
      rw [← e2''] at hx
      refine ⟨by rw [← e1'']; exact σ.reqs_bwd x hx, ?_⟩
      unfold inQ at *
      simp only [Bool.and_eq_true, decide_eq_true_eq] at *
      have a1 := σ.dinv_lt x.1 (by rw [← hd]; omega)
      have a2 := σ.dinv_lt x.2 (by rw [← hd]; exact hin.2)
      refine ⟨sortPair_sorted _, ?_⟩
      exact sortPair_in a1 a2
    · intro q hin
      unfold inQ at hin
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
      show sortPair (σ.dinv (sortPair (σ.dmap q.1, σ.dmap q.2)).1,
          σ.dinv (sortPair (σ.dmap q.1, σ.dmap q.2)).2) = q
      rw [sortPair_map σ.dinv (σ.dmap q.1, σ.dmap q.2)]
      show sortPair (σ.dinv (σ.dmap q.1), σ.dinv (σ.dmap q.2)) = q
      rw [σ.dinv_dmap q.1 (by omega), σ.dinv_dmap q.2 hin.2]
      exact if_pos hin.1
    · intro q hin
      unfold inQ at hin
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
      have hq : q.2 < r'.data := by rw [← hd]; exact hin.2
      show sortPair (σ.dmap (sortPair (σ.dinv q.1, σ.dinv q.2)).1,
          σ.dmap (sortPair (σ.dinv q.1, σ.dinv q.2)).2) = q
      rw [sortPair_map σ.dmap (σ.dinv q.1, σ.dinv q.2)]
      show sortPair (σ.dmap (σ.dinv q.1), σ.dmap (σ.dinv q.2)) = q
      rw [σ.dmap_dinv q.1 (by omega), σ.dmap_dinv q.2 hq]
      exact if_pos hin.1
  unfold rungElems
  rw [hd, hf, e1, e2, e1', e2', e1'', e2'']
  simp only [List.length_append]
  omega

/-- `counts_of_class` for every base: no cleanness hypothesis. -/
theorem counts_of_class_noclean {b r r' : RungRegime} {h h' : List RungEvent}
    (hr : replayRung h b = some r) (hr' : replayRung h' b = some r')
    (σ : Iso r r') :
    changes b h = changes b h' ∧ growths b h = growths b h' ∧ rest b h = rest b h' := by
  have hs := elems_iso_of_reach hr hr' σ
  have g1 := growths_counted h b r hr
  have g2 := growths_counted h' b r' hr'
  have c1 := changes_eq_growths_add_rest h b
  have c2 := changes_eq_growths_add_rest h' b
  have e1 := elems_eq_base_add_changes h hr
  have e2 := elems_eq_base_add_changes h' hr'
  have hd : r.data = r'.data := iso_data σ
  refine ⟨by omega, by omega, by omega⟩

/-- `recurrence_is_stutter` for every base. -/
theorem recurrence_noclean (h₁ h₂ : List RungEvent) {b r₁ r₂ : RungRegime}
    (hr₁ : replayRung h₁ b = some r₁)
    (hr₂ : replayRung (h₁ ++ h₂) b = some r₂)
    (σ : Iso r₂ r₁) : r₂ = r₁ ∧ changes r₁ h₂ = 0 := by
  rw [replay_append, hr₁] at hr₂
  have h2 : replayRung h₂ r₁ = some r₂ := hr₂
  have hz := (counts_of_class_noclean (b := r₁) (h := h₂) (h' := []) h2 rfl σ).1
  have hz' : changes r₁ h₂ = 0 := by rw [hz]; rfl
  exact ⟨still_of_no_changes h₂ r₁ r₂ h2 hz', hz'⟩

/-- `no_return_class` for every base. -/
theorem no_return_noclean {b b' r : RungRegime} {e : RungEvent} {h : List RungEvent}
    (hs : stepRung b e = some b')
    (hch : b' ≠ b) (hr : replayRung h b' = some r)
    (σ : Iso r b) : False := by
  have h1 : replayRung (e :: h) b = some r := by rw [replay_cons_some h hs]; exact hr
  have hz := (counts_of_class_noclean (b := b) (h := e :: h) (h' := []) h1 rfl σ).1
  have hc : changes b (e :: h) = changeW b b' + changes b' h := tally_cons _ hs
  have : changeW b b' = 1 := if_neg hch
  have : changes b [] = 0 := rfl
  omega

/-- `tally` stops at the first refused event, summing only the accepted prefix. -/
theorem tally_accepted_prefix_before_refusal
    (w : RungRegime → RungRegime → Nat)
    {b m : RungRegime} {e : RungEvent}
    (h₁ h₂ : List RungEvent)
    (hm : replayRung h₁ b = some m)
    (href : stepRung m e = none) :
    tally w b (h₁ ++ e :: h₂) = tally w b h₁ ∧
      replayRung (h₁ ++ e :: h₂) b = none := by
  constructor
  · rw [tally_append w h₁ (e :: h₂) b m hm, tally_cons_none w href]
    exact Nat.add_zero _
  · have hrep : ∀ (p : List RungEvent) (s : RungRegime),
        replayRung p s = some m → replayRung (p ++ e :: h₂) s = none := by
      intro p
      induction p with
      | nil =>
        intro s hs0
        have hb : s = m := Option.some.inj hs0
        subst hb
        exact replay_cons_none h₂ href
      | cons e0 es ih =>
        intro s hs0
        cases hs : stepRung s e0 with
        | none =>
          rw [replay_cons_none es hs] at hs0
          cases hs0
        | some s' =>
          rw [replay_cons_some es hs] at hs0
          rw [List.cons_append, replay_cons_some (es ++ e :: h₂) hs]
          exact ih s' hs0
    exact hrep h₁ b hm

/-- Whole-history tally that returns `none` if any event is refused by `stepRung`. -/
def tallyWhole (w : RungRegime → RungRegime → Nat) : RungRegime → List RungEvent → Option Nat
  | _, [] => some 0
  | r, e :: es =>
    match stepRung r e with
    | none => none
    | some r' =>
      match tallyWhole w r' es with
      | none => none
      | some k => some (w r r' + k)

/-- `tallyWhole` succeeds with `some k` iff `replayRung` succeeds on the whole history and `tally` produces `k`. -/
theorem tallyWhole_eq_some_iff
    (w : RungRegime → RungRegime → Nat) (b : RungRegime) (h : List RungEvent) (k : Nat) :
    tallyWhole w b h = some k ↔ (∃ r, replayRung h b = some r) ∧ tally w b h = k := by
  induction h generalizing b k with
  | nil =>
    constructor
    · intro hk
      cases hk
      exact ⟨⟨b, rfl⟩, rfl⟩
    · rintro ⟨_, hk⟩
      dsimp [tally] at hk
      subst hk
      rfl
  | cons e es ih =>
    cases hs : stepRung b e with
    | none =>
      constructor
      · intro hw
        simp only [tallyWhole, hs] at hw
        cases hw
      · rintro ⟨⟨r, hr⟩, _⟩
        rw [replay_cons_none es hs] at hr
        cases hr
    | some b' =>
      simp only [tallyWhole, hs, tally_cons w hs, replay_cons_some es hs]
      cases hsub : tallyWhole w b' es with
      | none =>
        simp only []
        constructor
        · intro hw
          cases hw
        · rintro ⟨hr, _⟩
          have hk' := (ih b' (tally w b' es)).mpr ⟨hr, rfl⟩
          rw [hsub] at hk'
          cases hk'
      | some k' =>
        simp only []
        have hih := (ih b' k').mp hsub
        constructor
        · intro hw
          have heq : w b b' + k' = k := Option.some.inj hw
          exact ⟨hih.1, by rw [hih.2, heq]⟩
        · rintro ⟨_, hk⟩
          rw [hih.2] at hk
          exact congrArg some hk

/-- `tallyWhole` refuses the history (`none`) iff `replayRung` refuses it (`none`). -/
theorem tallyWhole_none_iff_replay_none
    (w : RungRegime → RungRegime → Nat) (b : RungRegime) (h : List RungEvent) :
    tallyWhole w b h = none ↔ replayRung h b = none := by
  induction h generalizing b with
  | nil =>
    constructor
    · intro hw; cases hw
    · intro hr; cases hr
  | cons e es ih =>
    cases hs : stepRung b e with
    | none =>
      simp only [tallyWhole, hs, replay_cons_none es hs]
    | some b' =>
      simp only [tallyWhole, hs, replay_cons_some es hs]
      cases hsub : tallyWhole w b' es with
      | none =>
        have hrep := (ih b').mp hsub
        simp [hrep]
      | some _ =>
        simp only []
        constructor
        · intro hw; cases hw
        · intro hr
          have hnone := (ih b').mpr hr
          rw [hsub] at hnone
          cases hnone

/-- On a history with an accepted prefix `h₁` followed by a refused event `e`,
`tally` keeps the prefix sum whereas `tallyWhole` rejects the whole history. -/
theorem tally_vs_tallyWhole_on_rejected_history
    (w : RungRegime → RungRegime → Nat)
    {b m : RungRegime} {e : RungEvent}
    (h₁ h₂ : List RungEvent)
    (hm : replayRung h₁ b = some m)
    (href : stepRung m e = none) :
    tally w b (h₁ ++ e :: h₂) = tally w b h₁ ∧
      tallyWhole w b (h₁ ++ e :: h₂) = none := by
  have hpre := tally_accepted_prefix_before_refusal w h₁ h₂ hm href
  exact ⟨hpre.1, (tallyWhole_none_iff_replay_none w b (h₁ ++ e :: h₂)).mpr hpre.2⟩

end WitnessedDifference.RungRoundCounts
