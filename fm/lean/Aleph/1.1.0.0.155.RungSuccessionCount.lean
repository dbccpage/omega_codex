import Aleph.«1.1.0.0.154.RungRoundCounts»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/RungSuccessionCount.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Exact changing-count succession on `RungRegime`: corollaries, non-definability, regime no-return

Source: legacy repository 19L57G1, revision 217130a61a1c591d42f746f7508ffa27b6f7b03b, files
* `research/second_succession/lean/SecondSuccession/Count.lean` (`changes_counted`,
  `changes_path_free`, `changes_given_base`, `changes_from_genesis`, `changes_le_admitting`,
  `admitting_le_every`);
* `research/second_succession/lean/SecondSuccession/Readings.lean` (`every_not_given_base`,
  `admitting_not_given_base`, `changing_not_of_regime`, `base_matters`);
* `research/second_symmetry/lean/SecondSymmetry/Grow.lean` (`size_step`, `size_counts_changes`,
  `size_replay_mono`, `no_return`).

This module is a Lean 4.33 core-only reconstruction on Omega's carrier, `WdpBatch9.RungRegime`
with `stepRung` and `replayRung`. It imports `RungRoundCounts` (which re-exports
`RungIso`, `WdpBatch9`, `WdpBatch10`, `WdpBatch11`) and uses its `changes`, `changeW`,
`tally_cons`, `tally_cons_none`, `step_kinds`, `elems_eq_base_add_changes` and
`changingCount_eq_changes`, with `WdpBatch11.admittingCount_le_everyCount`, `everyCount`,
`admittingCount` and `changingCount`. `WdpBatch11.stepRung_change_eq_elems_diff` and
`WdpBatch9.replayRung_elems_le` are only cited in prose and are not used in any proof.

Layer: formal distinction. It is not a structural obstruction, not an operational
specification and not a performed witnessing.

## Content

* The exact law `rungElems r = rungElems b + changes b h` for every replayed history is
  `RungRoundCounts.elems_eq_base_add_changes` (`RungRoundCounts` derives it from its growth and rest split).
  It is cited here, not restated; `WdpBatch11.stepRung_change_eq_elems_diff` is its one-step
  form and `WdpBatch9.replayRung_elems_le` its inequality (cited, not used).
* Choice of count: the Nat-valued `RungRoundCounts.changes` is used (it is 0 on a refused
  event). `WdpBatch11.changingCount` is Option-valued; `RungRoundCounts.changingCount_eq_changes`
  ties them, and `changingCount_eq_size_diff` here gives the Option form of the law.
* Corollaries: `changes_path_free`, `changes_eq_size_sub`, `changes_from_genesis`.
* Order: `changes_le_admitting` (for every base and history, replayed or not), and
  `changes_le_admitting_le_every`, which adds `admittingCount_le_everyCount` by citation.
* Non-definability, as negative existentials: `every_not_given_base`, `admitting_not_given_base`
  (no `F` of base and regime reached gives the count), `changing_not_of_regime` (no `F` of the
  regime reached alone gives `changes`). Each is a statement over every candidate `F`; the
  concrete equalities of `WdpBatch11.rung6_succession_element_count_and_countermodels` are the
  witnesses' data and are not restated.
* `no_return`: after a changing first event no history returns to the base, and the element
  count has risen strictly. This is regime-level and has no `Clean`, `wf` or `Iso` hypothesis.
  The class-level statement is `RungRoundCounts.no_return_class` (over `RungIso.Iso`, `Clean`
  base); the regime-level one is not a corollary of it (an `Iso` is not available without
  well-formedness) but is derived from the law directly.
* Fixtures: `law_fixture`, `order_fixture`, `no_return_instance`, `stutter_returns`.

## Admissions, by name

* `S0_lean_core_host`: Lean 4.33 core as host logic.
* `M3_step_history_dynamics`: `stepRung` and `replayRung` index regimes by event histories.
* `S5_additive_cost_target`: the count of changing rounds is an additive cost of a history.
* Chosen reading of a round: the CHANGING reading of WdpBatch11 (a round is an event after which
  the regime differs); a chosen reading, not a derived one.
* Chosen carrier: `RungRegime`, element count `rungElems` counting list entries as listed.
* `DecidableEq RungRegime` (derived in WdpBatch9) decides whether a step changes the regime.
* The non-definability statements quantify over functions `F` on regimes: only functions of the
  stated arguments are excluded, not every readout of a history.

## Negative fixtures

* `stutter_returns`: a stutter step returns to the base, so `no_return` needs the hypothesis
  that the first event changes the regime.
* `order_fixture`: the order is strict in both places (`changes` below `admittingCount` below
  `everyCount`), so neither inequality is an equality.
* `law_fixture`: `rungElems` of the regime reached differs from the base's plus the history's
  length, so the law is about changing rounds only.

## Differences from the source, and what is not carried

* Restated: the legacy `changes_counted` is cited (`RungRoundCounts` carries it); `changes_given_base` becomes
  `changes_eq_size_sub`; the legacy Nat `changes` is `RungRoundCounts.changes`.
* New against the source: `changingCount_eq_size_diff`, the quantified form over every `F`.
* Dropped: `size_step`, `size_replay_mono`, duplicates of `WdpBatch10.stepRung_eq_or_elems_succ`
  and `WdpBatch9.replayRung_elems_le`.
* No minimum or lower bound is stated.
-/

namespace WitnessedDifference.RungSuccessionCount

open WitnessedDifference.WdpBatch9
open WitnessedDifference.WdpBatch11
open WitnessedDifference.RungRoundCounts

/-- Option form of the law: the changing count of a replayable history is the element difference. -/
theorem changingCount_eq_size_diff {b r : RungRegime} (h : List RungEvent)
    (hr : replayRung h b = some r) :
    changingCount b h = some (rungElems r - rungElems b) := by
  rw [changingCount_eq_changes, hr]
  have := elems_eq_base_add_changes h hr
  show some (changes b h) = some _
  rw [Option.some.injEq]
  omega

/-- The changing count is the element difference of the base and the regime reached. -/
theorem changes_eq_size_sub {b r : RungRegime} (h : List RungEvent)
    (hr : replayRung h b = some r) : changes b h = rungElems r - rungElems b := by
  have := elems_eq_base_add_changes h hr
  omega

/-- Path-freeness: two histories from one base reaching one regime have one changing count. -/
theorem changes_path_free {b r : RungRegime} {h h' : List RungEvent}
    (hr : replayRung h b = some r) (hr' : replayRung h' b = some r) :
    changes b h = changes b h' := by
  rw [changes_eq_size_sub h hr, changes_eq_size_sub h' hr']

/-- From genesis the changing count is the element count of the regime reached. -/
theorem changes_from_genesis {r : RungRegime} (h : List RungEvent)
    (hr : replayRung h genesisRegime = some r) : changes genesisRegime h = rungElems r := by
  rw [changes_eq_size_sub h hr]
  show rungElems r - 0 = rungElems r
  omega

/-- A stutter step has weight zero. -/
theorem changeW_supply {b b' : RungRegime} {t : Nat} (hs : stepRung b (.supply t) = some b') :
    changeW b b' = 0 := by
  have e : b = b' := Option.some.inj hs
  subst e
  exact if_pos rfl

/-- Unfolding of `admittingCount` over a first event. -/
theorem admittingCount_cons (e : RungEvent) (es : List RungEvent) :
    admittingCount (e :: es) = (if isAdmittingEvent e then 1 else 0) + admittingCount es := by
  unfold admittingCount
  cases e <;> simp only [List.filter_cons, isAdmittingEvent] <;> simp <;> omega

/-- A changing round is an admitting event. -/
theorem changeW_le_admitting {b b' : RungRegime} {e : RungEvent}
    (hs : stepRung b e = some b') : changeW b b' ≤ (if isAdmittingEvent e then 1 else 0) := by
  have h1 : changeW b b' ≤ 1 := by
    unfold changeW
    split <;> omega
  cases e with
  | supply t => rw [changeW_supply hs]; exact Nat.zero_le _
  | admitDatum => exact h1
  | admitForm a => exact h1
  | admitInst f args => exact h1
  | admitRuleAll f => exact h1
  | impose i j => exact h1

/-- The changing count is at most the admitting count, for every base and history. -/
theorem changes_le_admitting (h : List RungEvent) :
    ∀ b : RungRegime, changes b h ≤ admittingCount h := by
  induction h with
  | nil => intro b; exact Nat.le_refl 0
  | cons e es ih =>
    intro b
    rw [admittingCount_cons]
    cases hs : stepRung b e with
    | none =>
      have h0 : changes b (e :: es) = 0 := tally_cons_none changeW hs
      omega
    | some b' =>
      have h0 : changes b (e :: es) = changeW b b' + changes b' es := tally_cons _ hs
      have hi := ih b'
      have hw := changeW_le_admitting hs
      rw [h0]
      omega

/-- Order of the three readings: changing, admitting, every. -/
theorem changes_le_admitting_le_every (b : RungRegime) (h : List RungEvent) :
    changes b h ≤ admittingCount h ∧ admittingCount h ≤ everyCount h :=
  ⟨changes_le_admitting h b, admittingCount_le_everyCount h⟩

/-- No function of the base and the regime reached gives the EVERY count of replayed histories. -/
theorem every_not_given_base :
    ¬ ∃ F : RungRegime → RungRegime → Nat,
      ∀ (b r : RungRegime) (h : List RungEvent), replayRung h b = some r → F b r = everyCount h := by
  intro ⟨F, hF⟩
  have h1 := hF genesisRegime genesisRegime [] (by decide)
  have h2 := hF genesisRegime genesisRegime [.supply 0] (by decide)
  have : everyCount [] = everyCount [.supply 0] := by rw [← h1, ← h2]
  revert this
  decide

/-- No function of the base and the regime reached gives the ADMITTING count of replayed histories. -/
theorem admitting_not_given_base :
    ¬ ∃ F : RungRegime → RungRegime → Nat,
      ∀ (b r : RungRegime) (h : List RungEvent),
        replayRung h b = some r → F b r = admittingCount h := by
  intro ⟨F, hF⟩
  have h1 := hF genesisRegime baseR2L [.admitDatum, .admitDatum, .impose 0 1] (by decide)
  have h2 := hF genesisRegime baseR2L [.admitDatum, .admitDatum, .impose 0 1, .impose 0 1]
    (by decide)
  have : admittingCount [.admitDatum, .admitDatum, .impose 0 1] =
      admittingCount [.admitDatum, .admitDatum, .impose 0 1, .impose 0 1] := by
    rw [← h1, ← h2]
  revert this
  decide

/-- No function of the regime reached alone gives the CHANGING count across bases. -/
theorem changing_not_of_regime :
    ¬ ∃ F : RungRegime → Nat,
      ∀ (b r : RungRegime) (h : List RungEvent), replayRung h b = some r → changes b h = F r := by
  intro ⟨F, hF⟩
  have h1 := hF genesisRegime baseR2L [.admitDatum, .admitDatum, .impose 0 1] (by decide)
  have h2 := hF baseR2L baseR2L [] (by decide)
  have : changes genesisRegime [.admitDatum, .admitDatum, .impose 0 1] = changes baseR2L [] := by
    rw [h1, h2]
  revert this
  decide

/-- Regime-level no-return: after a changing first event, no history returns to the base. -/
theorem no_return {b b' r : RungRegime} {e : RungEvent} {h : List RungEvent}
    (hs : stepRung b e = some b') (hch : b' ≠ b) (hr : replayRung h b' = some r) :
    rungElems b < rungElems r ∧ r ≠ b := by
  have h1 := elems_eq_base_add_changes h hr
  have h2 : rungElems b' = rungElems b + 1 := by
    rcases step_kinds hs with ⟨heq, _⟩ | ⟨_, hd, _⟩ | ⟨_, hd, _⟩
    · exact absurd heq hch
    · exact hd
    · exact hd
  have hlt : rungElems b < rungElems r := by omega
  exact ⟨hlt, fun hc => by rw [hc] at hlt; omega⟩

/-- The law, the order and the strictness on one history from genesis. -/
theorem law_fixture :
    replayRung [.admitDatum, .admitForm 1, .supply 0] genesisRegime =
      some ⟨1, [1], [], [], []⟩ ∧
    changes genesisRegime [.admitDatum, .admitForm 1, .supply 0] = 2 ∧
    rungElems ⟨1, [1], [], [], []⟩ = 2 ∧
    rungElems ⟨1, [1], [], [], []⟩ ≠ rungElems genesisRegime +
      [RungEvent.admitDatum, .admitForm 1, .supply 0].length := by
  decide

/-- Both inequalities of the order are strict on suitable histories. -/
theorem order_fixture :
    changes genesisRegime [.admitDatum, .admitDatum, .impose 0 1, .impose 0 1] <
      admittingCount [.admitDatum, .admitDatum, .impose 0 1, .impose 0 1] ∧
    admittingCount [.admitDatum, .supply 0] < everyCount [.admitDatum, .supply 0] := by
  decide

/-- `no_return` applies: from genesis, one datum admitted, then a form. -/
theorem no_return_instance :
    stepRung genesisRegime .admitDatum = some ⟨1, [], [], [], []⟩ ∧
    replayRung [.admitForm 1] ⟨1, [], [], [], []⟩ = some ⟨1, [1], [], [], []⟩ ∧
    rungElems genesisRegime < rungElems ⟨1, [1], [], [], []⟩ ∧
    (⟨1, [1], [], [], []⟩ : RungRegime) ≠ genesisRegime :=
  ⟨by decide, by decide,
    (no_return (b := genesisRegime) (b' := ⟨1, [], [], [], []⟩) (e := .admitDatum)
      (h := [.admitForm 1])
      (by decide) (by decide) (by decide)).1,
    (no_return (b := genesisRegime) (b' := ⟨1, [], [], [], []⟩) (e := .admitDatum)
      (h := [.admitForm 1])
      (by decide) (by decide) (by decide)).2⟩

/-- Negative fixture: a stutter returns to the base, so `no_return` needs a changing first event. -/
theorem stutter_returns :
    stepRung baseR2L (.supply 0) = some baseR2L ∧ replayRung [] baseR2L = some baseR2L := by
  decide

end WitnessedDifference.RungSuccessionCount
