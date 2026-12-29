import WitnessedDifference.ScalarWalkIdentification
import WitnessedDifference.ScalarWalkStepCohomology

/-! Reachable preparations and observable equivalence in OWE-10601. -/

namespace WitnessedDifference.WalkReachableObservations

open WitnessedDifference.FiniteHermitianization WitnessedDifference.ScalarWalkNoMixing
open WitnessedDifference.ScalarWalkIdentification WitnessedDifference.ScalarWalkStepCohomology

/-- Attainable by a finite allowed word starting at one of precisely the listed preparations. -/
def Reachable {A S : Type} (act : A → S → S) (preps : S → Prop) (s : S) : Prop :=
  ∃ init, preps init ∧ ∃ w, run act w init = s

def Embedded {I : Type} (preps : (I → G) → Prop) (v : I → G × G) : Prop :=
  ∃ f, preps f ∧ prepare f = v

private theorem double_run {A I : Type} (act : A → (I → G) → I → G)
    (zero : ∀ a i, act a (fun _ => gzero) i = gzero) (w : List A) (f : I → G) :
    run (doubleAction act) w (prepare f) = prepare (run act w f) := by
  apply run_embed
  intro a s
  funext i
  simp [doubleAction, prepare, zero]

/-- Exact image of the reachable sector, also when only a restricted preparation set is allowed. -/
theorem reachable_double_iff {A I : Type} (act : A → (I → G) → I → G)
    (zero : ∀ a i, act a (fun _ => gzero) i = gzero)
    (preps : (I → G) → Prop) (v : I → G × G) :
    Reachable (doubleAction act) (Embedded preps) v ↔ Embedded (Reachable act preps) v := by
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, w, rfl⟩
    exact ⟨run act w f, ⟨f, hf, w, rfl⟩, (double_run act zero w f).symm⟩
  · rintro ⟨_, ⟨f, hf, w, rfl⟩, rfl⟩
    exact ⟨prepare f, ⟨f, hf, rfl⟩, w, double_run act zero w f⟩

theorem all_preps_zero_sector {A I : Type} (act : A → (I → G) → I → G)
    (zero : ∀ a i, act a (fun _ => gzero) i = gzero) (v : I → G × G) :
    Reachable (doubleAction act) (Embedded (fun _ => True)) v ↔ ∀ i, (v i).2 = gzero := by
  rw [reachable_double_iff act zero]
  constructor
  · rintro ⟨_, _, rfl⟩ i; rfl
  · intro silent
    refine ⟨fun i => (v i).1, ⟨_, trivial, [], rfl⟩, ?_⟩
    funext i
    exact Prod.ext rfl (silent i).symm

/-- The same site reading after every future word, including the empty word. -/
def Indistinguishable {A I S : Type} (act : A → S → S) (read : S → I → Q) (s t : S) : Prop :=
  ∀ (w : List A) (i : I), read (run act w s) i = read (run act w t) i

def scalarMass {I : Type} (f : I → G) (i : I) := gnorm (f i)

def siteMass {I : Type} (v : I → G × G) (i : I) := gnorm (v i).1 + gnorm (v i).2

/-- The image both preserves and reflects the equality of complete response tables. -/
theorem embedded_indistinguishable_iff {A I : Type} (act : A → (I → G) → I → G)
    (zero : ∀ a i, act a (fun _ => gzero) i = gzero) (f g : I → G) :
    Indistinguishable (doubleAction act) siteMass (prepare f) (prepare g) ↔
      Indistinguishable act scalarMass f g := by
  have obs (w : List A) (s : I → G) (i : I) :
      siteMass (run (doubleAction act) w (prepare s)) i = scalarMass (run act w s) i :=
    spectator_mass act zero w s i
  constructor <;> intro h w i
  · simpa only [obs] using h w i
  · simpa only [obs] using (show scalarMass (run act w f) i = scalarMass (run act w g) i from h w i)

/-- Unit phases followed by site relabellings. Only pointwise readings are used. -/
def phaseShift {A I : Type} (phase : A → I → G) (shift : A → I → I)
    (a : A) (f : I → G) (i : I) := gmul (phase a i) (f (shift a i))

theorem phase_shift_observations_iff {A I : Type} (phase : A → I → G) (shift : A → I → I)
    (unit : ∀ a i, gnorm (phase a i) = 1) (f g : I → G) :
    Indistinguishable (phaseShift phase shift) scalarMass f g ↔ ∀ i, gnorm (f i) = gnorm (g i) := by
  constructor
  · intro h; exact h []
  · intro h w
    induction w generalizing f g with
    | nil => exact h
    | cons a w ih =>
      apply ih
      intro i
      simp only [phaseShift, gnorm_mul, unit, Q.one_mul, h]

/-- The same observable class contains distinct reachable preparations even with all sites read. -/
theorem constant_phase_control {A : Type} (phase : A → Unit → G) (shift : A → Unit → Unit)
    (unit : ∀ a i, gnorm (phase a i) = 1) :
    (fun _ : Unit => gone) ≠ (fun _ => gi) ∧
    Indistinguishable (phaseShift phase shift) scalarMass (fun _ => gone) (fun _ => gi) := by
  constructor
  · intro h
    have bad : (1 : Q) = 0 := congrArg GaussianRat.re (congrFun h ())
    exact (by decide +kernel : (1 : Q) ≠ 0) bad
  · apply (phase_shift_observations_iff _ _ unit _ _).2
    intro i
    decide +kernel

/-- The unnormalized constant spatial mode on the period-five lattice. -/
private def five (a b c d e : G) : G := gadd (gadd (gadd (gadd a b) c) d) e

def totals (ψ : TwoCompState) : G × G :=
  (five (ψ 0).1 (ψ 1).1 (ψ 2).1 (ψ 3).1 (ψ 4).1,
   five (ψ 0).2 (ψ 1).2 (ψ 2).2 (ψ 3).2 (ψ 4).2)

def zeroModeMass (ψ : TwoCompState) : Q := gnorm (totals ψ).1 + gnorm (totals ψ).2

def PeriodFive (ψ : TwoCompState) : Prop := ∀ x, ψ (x + 5) = ψ x

private def addPair (a b : G × G) : G × G := (gadd a.1 b.1, gadd a.2 b.2)

private theorem coin_add (a b : G × G) :
    pythCoin (addPair a b) = addPair (pythCoin a) (pythCoin b) := by
  apply Prod.ext <;> apply gaussian_ext <;> simp only [pythCoin, addPair, gmul, gadd] <;> rat_ring

private theorem rotate_five (a b c d e : G) : five e a b c d = five a b c d e := by
  apply gaussian_ext <;> simp only [five, gadd] <;> rat_ring

theorem totals_walk (ψ : TwoCompState) (period : PeriodFive ψ) :
    totals (spinorWalk ψ) = pythCoin (totals ψ) := by
  change _ = pythCoin (addPair (addPair (addPair (addPair (ψ 0) (ψ 1)) (ψ 2)) (ψ 3)) (ψ 4))
  simp only [coin_add]
  have left : ψ (-1) = ψ 4 := (period (-1)).symm
  have right : ψ 5 = ψ 0 := period 0
  apply Prod.ext
  · change five (pythCoin (ψ (-1))).1 (pythCoin (ψ 0)).1 (pythCoin (ψ 1)).1
       (pythCoin (ψ 2)).1 (pythCoin (ψ 3)).1 = _
    rw [left]
    apply rotate_five
  · change five (pythCoin (ψ 1)).2 (pythCoin (ψ 2)).2 (pythCoin (ψ 3)).2
       (pythCoin (ψ 4)).2 (pythCoin (ψ 5)).2 = _
    rw [right]
    exact (rotate_five _ _ _ _ _).symm

theorem zero_mode_walk (ψ : TwoCompState) (period : PeriodFive ψ) :
    zeroModeMass (spinorWalk ψ) = zeroModeMass ψ := by
  unfold zeroModeMass
  rw [totals_walk ψ period]
  exact pythCoin_preserves_norm _

inductive CoinAction where
  | forward
  | backward

def coinAct : CoinAction → TwoCompState → TwoCompState
  | .forward => spinorWalk
  | .backward => adjSpinorWalk

private theorem adj_periodic (ψ : TwoCompState) (h : PeriodFive ψ) : PeriodFive (adjSpinorWalk ψ) := by
  intro x
  unfold adjSpinorWalk
  rw [show x + 5 + 1 = (x + 1) + 5 by omega, h, show x + 5 - 1 = (x - 1) + 5 by omega, h]

/-- Includes arbitrary inverse steps even when only forward waiting is an authorized operation. -/
theorem coin_words_conserve (w : List CoinAction) (ψ : TwoCompState) (h : PeriodFive ψ) :
    zeroModeMass (run coinAct w ψ) = zeroModeMass ψ := by
  induction w generalizing ψ with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | forward =>
      exact (ih _ (spinorWalk_periodic 5 ψ h)).trans (zero_mode_walk ψ h)
    | backward =>
      have hp := adj_periodic ψ h
      have undo : spinorWalk (adjSpinorWalk ψ) = ψ := funext (spinorWalk_right_unitary ψ)
      have conserved := zero_mode_walk (adjSpinorWalk ψ) hp
      rw [undo] at conserved
      exact (ih _ hp).trans conserved.symm

def returnState : TwoCompState := spinorWalk (spinorWalk (deltaSpinor 5))

/-- Negate only the first component at site zero modulo five. A candidate state, not a control. -/
def flipAtOrigin (ψ : TwoCompState) (x : Int) : G × G :=
  if x % 5 = 0 then (gneg (ψ x).1, (ψ x).2) else ψ x

def flippedReturn := flipAtOrigin returnState

theorem flipped_same_current_readings (x : Int) :
    siteMass flippedReturn x = siteMass returnState x := by
  unfold siteMass flippedReturn flipAtOrigin
  split <;> rename_i h
  · simp only [gnorm, gneg]
    rat_ring
  · rfl

theorem flipped_witness :
    zeroModeMass (deltaSpinor 5) = 1 ∧ zeroModeMass flippedReturn = (1201 / 625 : Q) ∧
    siteMass (spinorWalk returnState) 1 = (10512 / 15625 : Q) ∧
    siteMass (spinorWalk flippedReturn) 1 = (1296 / 15625 : Q) := by
  decide +kernel

theorem flipped_unreachable (w : List CoinAction) : run coinAct w (deltaSpinor 5) ≠ flippedReturn := by
  intro h
  have period : PeriodFive (deltaSpinor 5) := by
    intro x
    simp only [deltaSpinor, Int.add_emod_right]
  have conserved := coin_words_conserve w (deltaSpinor 5) period
  rw [h, flipped_witness.1, flipped_witness.2.1] at conserved
  exact (by decide +kernel : (1201 / 625 : Q) ≠ 1) conserved

/-- The reference state is in the prepared orbit; the two states disagree under a one-letter probe. -/
theorem forward_probe :
    run coinAct [.forward, .forward] (deltaSpinor 5) = returnState ∧
    ¬ Indistinguishable coinAct siteMass returnState flippedReturn := by
  refine ⟨rfl, ?_⟩
  intro same
  have equal := same [.forward] 1
  change siteMass (spinorWalk returnState) 1 = siteMass (spinorWalk flippedReturn) 1 at equal
  rw [flipped_witness.2.2.1, flipped_witness.2.2.2] at equal
  exact (by decide +kernel : (10512 / 15625 : Q) ≠ 1296 / 15625) equal

/-- A circuit that implements this phase gate on all states cannot be built from the fixed walk
    and its inverse. This conclusion already follows on the actual reachable return state. -/
theorem local_flip_not_generated (w : List CoinAction) :
    run coinAct w returnState ≠ flipAtOrigin returnState := by
  exact flipped_unreachable (.forward :: .forward :: w)

theorem return_totals :
    totals returnState = (⟨-(7 / 25), 0⟩, ⟨-(24 / 25), 0⟩) ∧
    totals flippedReturn = (⟨1, 0⟩, ⟨-(24 / 25), 0⟩) := by
  constructor <;> apply Prod.ext <;> apply gaussian_ext <;> decide +kernel

#print axioms reachable_double_iff
#print axioms all_preps_zero_sector
#print axioms embedded_indistinguishable_iff
#print axioms phase_shift_observations_iff
#print axioms constant_phase_control
#print axioms totals_walk
#print axioms zero_mode_walk
#print axioms coin_words_conserve
#print axioms flipped_same_current_readings
#print axioms flipped_witness
#print axioms flipped_unreachable
#print axioms forward_probe
#print axioms local_flip_not_generated
#print axioms return_totals

end WitnessedDifference.WalkReachableObservations
