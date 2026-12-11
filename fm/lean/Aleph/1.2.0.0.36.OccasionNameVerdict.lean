import Aleph.«1.2.0.0.35.OccasionNameBinding»

/-!
# Aleph.«1.2.0.0.36.OccasionNameVerdict»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/OccasionNameVerdict.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.36.OccasionNameVerdict` is a filing address.
-/


/-! What a realized crossing record warrants about the name displayed on it.
The speaker, roster, and encounter scope are fixed throughout each comparison. -/

namespace OmegaCodex.Cosmos.OccasionNameVerdict

open EncounterPerformance OccasionNameBinding PartnerNameWarrant

inductive Verdict where
  | confirmed | refuted | unresolved
  deriving DecidableEq, Repr

/-- Read the displayed name and this speaker's sighting. Even in a blind spot,
the speaker who stayed put can rule out their own name on the arrival tag. -/
def readVerdict (side : Bool) (tag : Fin 3) : Option Bool → Verdict
  | some crossed => if arrives side crossed = tag then .confirmed else .refuted
  | none => if tag = occupant speakers side then .refuted else .unresolved

def verdict (side : Bool) (h : Trial) : Verdict :=
  readVerdict side h.tag (sight h)

private theorem arrivals_exclude_self :
    ∀ (s c : Bool), arrives s c ≠ occupant speakers s := by decide

private theorem other_arrives :
    ∀ (s : Bool) (tag : Fin 3), tag ≠ occupant speakers s →
      ∃ c : Bool, arrives s c = tag := by decide

/-- Exact negative warrant. In the blind spot either movement is possible. -/
theorem warrants_refutation_iff (scope : Nat) (side : Bool) (h : Trial) :
    WarrantsAt (view scope side) (fun k => ¬ tagFits side k) h ↔
      h.tag = occupant speakers side ∨ (h.clear = true ∧ ¬ tagFits side h) := by
  rw [warrantsAt_iff]
  constructor
  · intro all
    cases vis : h.clear with
    | true => exact Or.inr ⟨rfl, all h rfl⟩
    | false =>
      apply Or.inl
      by_cases own : h.tag = occupant speakers side
      · exact own
      · obtain ⟨c, hit⟩ := other_arrives side h.tag own
        exact False.elim (all ⟨c, false, h.tag⟩ (by simp [view, sight, vis]) hit)
  · intro refutes k same
    have tagEq : k.tag = h.tag := congrArg (fun x => x.2.2.2.1) same
    rcases refutes with own | ⟨clear, miss⟩
    · exact fun hit => arrivals_exclude_self side k.crossed (hit.trans (tagEq.trans own))
    · have sameSight : sight k = sight h := congrArg (fun x => x.2.2.2.2) same
      have seen : sight k = some h.crossed := by rw [sameSight]; simp [sight, clear]
      cases ck : k.clear with
      | false => simp [sight, ck] at seen
      | true =>
        have crossed : k.crossed = h.crossed := by simpa [sight, ck] using seen
        simpa [tagFits, crossed, tagEq] using miss

private theorem reading_table : ∀ (s c visible : Bool) (tag : Fin 3),
    let v := readVerdict s tag (if visible then some c else none)
    (v = .confirmed ↔ visible = true ∧ arrives s c = tag) ∧
    (v = .refuted ↔ tag = occupant speakers s ∨ (visible = true ∧ arrives s c ≠ tag)) ∧
    (v = .unresolved ↔ visible = false ∧ tag ≠ occupant speakers s) := by decide

theorem confirmed_iff_warrants (scope : Nat) (side : Bool) (h : Trial) :
    verdict side h = .confirmed ↔ WarrantsAt (view scope side) (tagFits side) h :=
  (reading_table side h.crossed h.clear h.tag).1.trans (warrants_binding_iff ..).symm

theorem refuted_iff_warrants (scope : Nat) (side : Bool) (h : Trial) :
    verdict side h = .refuted ↔ WarrantsAt (view scope side) (fun k => ¬ tagFits side k) h :=
  (reading_table side h.crossed h.clear h.tag).2.1.trans (warrants_refutation_iff ..).symm

theorem unresolved_iff (side : Bool) (h : Trial) :
    verdict side h = .unresolved ↔ h.clear = false ∧ h.tag ≠ occupant speakers side :=
  (reading_table side h.crossed h.clear h.tag).2.2

theorem unresolved_iff_neither_warrant (scope : Nat) (side : Bool) (h : Trial) :
    verdict side h = .unresolved ↔
      ¬ WarrantsAt (view scope side) (tagFits side) h ∧
      ¬ WarrantsAt (view scope side) (fun k => ¬ tagFits side k) h := by
  rw [← confirmed_iff_warrants, ← refuted_iff_warrants]
  cases verdict side h <;> decide

/-- All three records on a side display the same name. R and U have the
same actual crossing; only the visibility of the crossing differs. -/
def exemplar (side : Bool) : Verdict → Trial
  | .confirmed => ⟨false, true, occupant speakers (!side)⟩
  | .refuted => ⟨true, true, occupant speakers (!side)⟩
  | .unresolved => ⟨true, false, occupant speakers (!side)⟩

theorem verdict_exemplar (side : Bool) (v : Verdict) : verdict side (exemplar side v) = v := by
  cases side <;> cases v <;> decide

private def trials : List Trial :=
  [false, true].flatMap fun c => [false, true].flatMap fun visible =>
    ([0, 1, 2] : List (Fin 3)).map fun tag => ⟨c, visible, tag⟩

private def histogram (xs : List Verdict) : Nat × Nat × Nat :=
  (xs.count .confirmed, xs.count .refuted, xs.count .unresolved)

/-- Fixed scope and speaker. A blind crossing has one view per tag, even
though two histories yield it. The histogram order is confirmed, refuted, unresolved. -/
theorem trial_and_view_counts (side : Bool) :
    histogram (trials.map (verdict side)) = (2, 6, 4) ∧
    histogram (((trials.map fun h => (h.tag, sight h)).eraseDups).map
      fun x => readVerdict side x.1 x.2) = (2, 5, 2) := by
  cases side <;> decide

end OmegaCodex.Cosmos.OccasionNameVerdict
