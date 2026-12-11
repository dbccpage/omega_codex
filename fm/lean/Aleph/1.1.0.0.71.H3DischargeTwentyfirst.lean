/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3DischargeTwentyfirst.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Twenty-first discharge: a refused identification stays out of the closure

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `paper/twentyfirst/paper.md`, `lean4/Twentyfirst/Refusal.lean`.

Task: record that refusing the identification of the two named terms leaves the
given state, that adding a term and removing the assertion change that state,
and that the closure of non-refused steps does not contain the identification image.
Comparison class: addition of a term, removal of the assertion, and identification
only when the image is legal. The image used here sets `legal` false, so
identification is not a step.
Cost measure: the number of performed changes. The refused identification is not
performed.
This closure is not the historical reach. Nothing is imported.
The bound-3, 12-round refusing exploration is not this statement.
Core Lean only. No Mathlib.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3DischargeTwentyfirst

structure St where
  n : Nat
  asserted : Bool
  legal : Bool
  deriving DecidableEq, Repr

def given : St := ⟨2, true, true⟩

def addTerm (s : St) : St := ⟨s.n + 1, s.asserted, s.legal⟩

def removeArb (s : St) : St := ⟨s.n, false, s.legal⟩

def identifyImage (s : St) : St := ⟨s.n - 1, false, false⟩

def refuseIdentify (s : St) : St := s

inductive Step : St → St → Prop where
  | addTerm (s : St) (h : s.legal = true) : Step s (addTerm s)
  | remove (s : St) (h : s.legal = true) (ha : s.asserted = true) : Step s (removeArb s)
  | identify (s : St) (h : s.legal = true) (hl : (identifyImage s).legal = true) :
      Step s (identifyImage s)

inductive Reach : St → St → Prop where
  | refl (s : St) : Reach s s
  | step {s t u : St} : Reach s t → Step t u → Reach s u

theorem false_eq_true_elim (h : false = true) : False := by
  cases h

theorem refusal_leaves_given : refuseIdentify given = given := rfl

theorem identify_image_spec : identifyImage given = ⟨1, false, false⟩ := rfl

theorem add_changes_given : addTerm given ≠ given := by
  decide

theorem remove_changes_given : removeArb given ≠ given := by
  decide

theorem refusal_is_not_the_image : refuseIdentify given ≠ identifyImage given := by
  decide

theorem step_target_legal {s t : St} : Step s t → t.legal = true
  | Step.addTerm _ hs => hs
  | Step.remove _ hs _ => hs
  | Step.identify _ _ hl => hl

theorem reach_target_legal {s t : St} : Reach s t → s.legal = true → t.legal = true
  | Reach.refl _, hs => hs
  | Reach.step _ st, _ => step_target_legal st

theorem identify_given_refused : ¬ Step given (identifyImage given) := by
  intro h
  have ht : (identifyImage given).legal = true := step_target_legal h
  have hf : (identifyImage given).legal = false := rfl
  exact False.elim (false_eq_true_elim (Eq.trans hf.symm ht))

theorem refusal_continues_by_a_term : Step given (addTerm given) :=
  Step.addTerm given rfl

theorem refusal_continues_by_removal : Step given (removeArb given) :=
  Step.remove given rfl rfl

theorem add_in_closure : Reach given (addTerm given) :=
  Reach.step (Reach.refl given) refusal_continues_by_a_term

theorem remove_in_closure : Reach given (removeArb given) :=
  Reach.step (Reach.refl given) refusal_continues_by_removal

theorem refusal_does_not_enter : ¬ Reach given (identifyImage given) := by
  intro h
  have ht : (identifyImage given).legal = true := reach_target_legal h rfl
  have hf : (identifyImage given).legal = false := rfl
  exact False.elim (false_eq_true_elim (Eq.trans hf.symm ht))

/-
Checked refusal on `St`: `refusal_does_not_enter`.
`Hist` is a different structure. `mark = true` means a loop is present.
Add-one-term increases `n` and keeps `mark`.
Removal is allowed only while `mark` is false and keeps `n`.
No `HistStep` constructor writes `histImage` from `histGiven`.
-/

structure Hist where
  n : Nat
  mark : Bool
  deriving DecidableEq, Repr

def histGiven : Hist := ⟨2, false⟩

def histImage : Hist := ⟨1, true⟩

def histAddTerm (s : Hist) : Hist := ⟨s.n + 1, s.mark⟩

def histRemove (s : Hist) : Hist := ⟨s.n, s.mark⟩

inductive HistStep : Hist → Hist → Prop where
  | addTerm (s : Hist) : HistStep s (histAddTerm s)
  | remove (s : Hist) (hm : s.mark = false) : HistStep s (histRemove s)

inductive HistReach : Hist → Hist → Prop where
  | refl (s : Hist) : HistReach s s
  | step {s t u : Hist} : HistReach s t → HistStep t u → HistReach s u

theorem hist_step_keeps_unmarked {s t : Hist} : HistStep s t → s.mark = false → t.mark = false
  | HistStep.addTerm _, hs => hs
  | HistStep.remove _ _, hs => hs

theorem hist_reach_keeps_unmarked {s t : Hist} (h : HistReach s t) (hs : s.mark = false) :
    t.mark = false := by
  induction h with
  | refl => exact hs
  | step _ st ih => exact hist_step_keeps_unmarked st ih

theorem hist_image_outside : ¬ HistReach histGiven histImage := by
  intro h
  have ht : histImage.mark = false := hist_reach_keeps_unmarked h rfl
  have hf : histImage.mark = true := rfl
  exact False.elim (false_eq_true_elim (Eq.trans ht.symm hf))

theorem carriers_differ : identifyImage given = ⟨1, false, false⟩ ∧ histImage = ⟨1, true⟩ :=
  And.intro identify_image_spec rfl

end WitnessedDifference.H3DischargeTwentyfirst
