import Aleph.«1.2.0.0.48.TwoSidedCorrection»

/-!
# Aleph.«1.2.0.0.49.TwoSidedCorrectionControls»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/TwoSidedCorrectionControls.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.49.TwoSidedCorrectionControls` is a filing address.
-/


/-!
Independent controls for the two-sided pressure example. Combining the two
local records grants additional information. A collation can also associate
unchanged records with different occurrences.
-/

set_option autoImplicit false

namespace OmegaCodex.Cosmos.CorrectionReview

open EncounterPerformance TwoSidedCorrection

/-- This conditional test concerns a single stationary response function. -/
theorem opposite_pulses_test_stationary (f : Bool → Bool) (first : Bool)
    (one : f first = !first) (two : f (!first) = first) : ∀ p, f p = !p := by
  cases first <;> intro p <;> cases p <;> first | exact one | exact two

def pooledView (s : Session) : View × View := (leftView s, rightView s)

private theorem person_of_moved (d : Driver) (h : ownMotion d = true) : d = .person := by
  cases d <;> cases h <;> rfl

/-- In the full stated driver table, the two acceptances together suffice.
Access to the pooled view would be a new term for either voice. -/
theorem pooled_accept_iff (s : Session) :
    (readsLeft (pooledView s).1 ∧ readsRight (pooledView s).2) ↔ bothAnswered s := by
  constructor
  · rintro ⟨l, r⟩
    have hl := of_decide_eq_true l
    have hr := of_decide_eq_true r
    exact ⟨hl.1, hr.1, person_of_moved _ hl.2.2.1, person_of_moved _ hr.2.2.1⟩
  · rintro ⟨kl, kr, dl, dr⟩
    have leftAllowed : restricted s.left.driver := dl ▸ True.intro
    have rightAllowed : restricted s.right.driver := dr ▸ True.intro
    exact ⟨(accepted_iff false _ _ rightAllowed).mpr ⟨kl, kr, dl, dr⟩,
      (accepted_iff true _ _ leftAllowed).mpr ⟨kr, kl, dr, dl⟩⟩

/-- Two local records have been collected. The two occasion labels describe
where those records came from. The displayed records omit those labels. -/
structure Collation where
  recorded : Session
  leftOccasion : Bool
  rightOccasion : Bool

def together (c : Collation) : Prop :=
  bothAnswered c.recorded ∧ c.leftOccasion = c.rightOccasion

def report (c : Collation) := pooledView c.recorded

/-- Gluing copies of valid records can change the common-occasion claim.
The same pooled record at the live history defeats every report-only reader. -/
theorem split_occasion (l r : Bool) :
    let s := (live l r).val
    let same : Collation := ⟨s, false, false⟩
    let split : Collation := ⟨s, false, true⟩
    together same ∧ ¬ together split ∧ report same = report split ∧
      ¬ WarrantsAt report together same := by
  dsimp only
  refine ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩, fun h => Bool.noConfusion h.2, rfl, ?_⟩
  intro w
  have h := (warrantsAt_iff _ _ _).mp w ⟨(live l r).val, false, true⟩ rfl
  exact Bool.noConfusion h.2

end OmegaCodex.Cosmos.CorrectionReview
