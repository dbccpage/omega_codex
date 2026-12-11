import WitnessedDifference.RungRoundCounts

/-!
# Aleph.«0.3.5.0.5.SuccessionDuration»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U0/SuccessionDuration.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
This module is not imported from Aleph.lean. WitnessedDifference.RungRoundCounts is not a lake root. The declarations in this file stay.
-/

namespace OmegaCodexEschaton.SuccessionDuration

open WitnessedDifference.WdpBatch9 WitnessedDifference.WdpBatch11
open WitnessedDifference.RungRoundCounts

private abbrev LogState := RungRegime × List Nat × Nat

/-- Induction with an arbitrary accumulated prefix lets us inspect the existing duration fold. -/
private theorem fold_counts (advance : LogState → RungEvent → Option LogState)
    (one : ∀ b c e segs tail, stepRung b e = some c →
      ∃ ss t, advance (b, segs, tail) e = some (c, ss, t) ∧
        ss.length = segs.length + growthW b c ∧
        ss.sum + t = segs.sum + tail + restW b c)
    (h : List RungEvent) {b r : RungRegime} (hr : replayRung h b = some r)
    (segs : List Nat) (tail : Nat) :
    ∃ ss t, h.foldlM advance (b, segs, tail) = some (r, ss, t) ∧
      ss.length = segs.length + growths b h ∧
      ss.sum + t = segs.sum + tail + rest b h := by
  induction h generalizing b segs tail with
  | nil =>
    have eq : b = r := Option.some.inj hr
    subst b
    exact ⟨segs, tail, rfl, by simp [growths, tally], by simp [rest, tally]⟩
  | cons e es ih =>
    cases hs : stepRung b e with
    | none => rw [replay_cons_none es hs] at hr; cases hr
    | some c =>
      rw [replay_cons_some es hs] at hr
      obtain ⟨ss, t, ha, hlen, hsum⟩ := one b c e segs tail hs
      obtain ⟨out, last, hfold, hout, hlast⟩ := ih hr ss t
      refine ⟨out, last, ?_, ?_, ?_⟩
      · simpa [List.foldlM_cons, ha] using hfold
      · have hg : growths b (e :: es) = growthW b c + growths c es := tally_cons _ hs
        omega
      · have hq : rest b (e :: es) = restW b c + rest c es := tally_cons _ hs
        omega

/-- On every successful native replay, one segment closes per growth and every rest round
occurs in exactly one closed segment or the final tail. -/
theorem segment_counts (h : List RungEvent) {b r : RungRegime}
    (hr : replayRung h b = some r) :
    ∃ ss t, durationSegments b h = some (ss, t) ∧
      ss.length = growths b h ∧ ss.sum + t = rest b h := by
  unfold durationSegments
  generalize hadv : (fun (st : LogState) e =>
    let (r, segs, curRest) := st
    match stepRung r e with
    | none => none
    | some r' =>
      if r' == r then some (r', segs, curRest)
      else if r'.data > r.data then some (r', segs ++ [curRest], 0)
      else some (r', segs, curRest + 1)) = advance
  have one : ∀ b c e (segs : List Nat) tail, stepRung b e = some c →
      ∃ ss t, advance (b, segs, tail) e = some (c, ss, t) ∧
        ss.length = segs.length + growthW b c ∧ ss.sum + t = segs.sum + tail + restW b c := by
    intro b c e segs tail hs
    rw [← hadv]
    rcases step_kinds hs with ⟨eq, hg, hq, _⟩ | ⟨hd, _, hg, hq, _⟩ | ⟨hd, he, hg, hq, _⟩
    · subst c
      exact ⟨segs, tail, by simp [hs], by simp [hg], by simp [hq]⟩
    · have ne : c ≠ b := fun eq => by subst c; omega
      have grows : b.data < c.data := by omega
      exact ⟨segs ++ [tail], 0, by simp [hs, ne, grows], by simp [hg], by simp [hq]⟩
    · have ne : c ≠ b := fun eq => by subst c; omega
      exact ⟨segs, tail + 1, by simp [hs, ne, hd], by simp [hg], by simp [hq, Nat.add_assoc]⟩
  obtain ⟨ss, t, hfold, hlen, hsum⟩ := fold_counts advance one h hr [] 0
  exact ⟨ss, t, by simp [hfold], by simpa using hlen, by simpa using hsum⟩

/-- The aggregate is determined by the start and finish of a successful history. -/
theorem endpoint_totals (h : List RungEvent) {b r : RungRegime}
    (hr : replayRung h b = some r) :
    ∃ ss t, durationSegments b h = some (ss, t) ∧
      ss.length = growthCountFromState b r ∧ ss.sum + t = restSumFromState b r := by
  obtain ⟨ss, t, he, hg, hq⟩ := segment_counts h hr
  obtain ⟨g, q⟩ := growths_rest_from_regimes h hr
  exact ⟨ss, t, he, hg.trans g, hq.trans q⟩

/-- Even with genesis fixed there is no endpoint decoder for the whole duration vector. -/
theorem no_duration_decoder :
    ¬ ∃ f : RungRegime → List Nat × Nat, ∀ h r, replayRung h genesisRegime = some r →
      durationSegments genesisRegime h = some (f r) := by
  rintro ⟨f, hf⟩
  obtain ⟨_, same, success, first, second⟩ := rung7_duration_under_changing_and_gap_countermodels
  cases hres : replayRung durHistoryGapBeforeSecondGrowth genesisRegime with
  | none => rw [hres] at success; cases success
  | some r =>
    have h1 := hf _ _ hres
    have h2 := hf _ _ (same.symm.trans hres)
    rw [first] at h1
    rw [second] at h2
    have bad := h1.trans h2.symm
    contradiction

end OmegaCodexEschaton.SuccessionDuration

#print axioms OmegaCodexEschaton.SuccessionDuration.segment_counts
#print axioms OmegaCodexEschaton.SuccessionDuration.endpoint_totals
#print axioms OmegaCodexEschaton.SuccessionDuration.no_duration_decoder
