import WitnessedDifference.DiscreteSchrodingerRefinement
import WitnessedDifference.WalkReachableObservations

/-! OWE-10601. The periodic propagator and a row operation used when constructing it
    have different actions on the constant spatial mode. -/

namespace WitnessedDifference.WalkSiteControl

open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.DiscreteSchrodingerRefinement
open WitnessedDifference.ScalarWalkNoMixing (G)
open WitnessedDifference.ScalarWalkStepCohomology (TwoCompState spinorWalk deltaSpinor)
open WitnessedDifference.WalkReachableObservations

private theorem sum_permuted {N : Nat} (s t : Fin N → Fin N) (st : ∀ i, s (t i) = i)
    (ts : ∀ i, t (s i) = i) (f : VecN N) : sumFinG (fun i => f (s i)) = sumFinG f :=
  sumFin_bij gzero gadd gadd_assoc gadd_comm gadd_zero gzero_add s t st ts f

/-- Telescoping on the actual periodic Laplacian, for every positive lattice size. -/
theorem lap_sum_zero {N : Nat} (h : 0 < N) (L : Q) (f : VecN N) :
    sumFinG (lapOp h L f) = gzero := by
  unfold lapOp
  rw [sumFinG_gscale, sumFinG_gsub, sumFinG_gscale, sumFinG_add,
      sum_permuted (shiftR h) (shiftL h) (shiftR_shiftL h) (shiftL_shiftR h),
      sum_permuted (shiftL h) (shiftR h) (shiftL_shiftR h) (shiftR_shiftL h)]
  apply gaussian_ext <;> simp only [gscale, gsub, gadd, gzero] <;> rat_ring

private theorem generator_sum_zero {N : Nat} (h : 0 < N) (L τ : Q) (f : VecN N) :
    sumFinG (cayleyGenOp h L τ f) = gzero := by
  unfold cayleyGenOp vscaleG
  rw [sumFinG_mul_left, lap_sum_zero, gmul_zero]

/-- Both the implicit input and explicit output of the Cayley step have the same
    component sum as the resolvent state. No extra assumption about a local stencil. -/
theorem cayley_keeps_sum {N : Nat} (h : 0 < N) (L τ : Q) (f : VecN N) :
    sumFinG (cayleyStep h L τ f) = sumFinG f := by
  let v := cayleyResolventOp h L τ f
  have input := congrArg sumFinG (cayleyResolvent_right h L τ f)
  change sumFinG (fun i => gadd (v i) (cayleyGenOp h L τ v i)) = sumFinG f at input
  rw [sumFinG_add, generator_sum_zero, gadd_zero] at input
  rw [cayleyStep_eq_sub_resolvent]
  change sumFinG (fun i => gsub (v i) (cayleyGenOp h L τ v i)) = sumFinG f
  rw [sumFinG_gsub, generator_sum_zero, gsub_eq_add_neg]
  have hz : gneg gzero = gzero := by apply gaussian_ext <;> exact Q.neg_zero
  rw [hz, gadd_zero, input]

/-- Exact action of the owner's elementary matrix on a vector, for the supplied row. -/
theorem elemScale_action {N : Nat} (r i : Fin N) (c : GaussianRat) (v : VecN N) :
    matVec (elemScaleMat N r c) v i = if i = r then gmul c (v i) else v i := by
  let columns : MatG N := fun k _ => v k
  exact elemScale_mul r c columns i i

inductive Channel where | upper | lower

abbrev Channels := VecN 5 × VecN 5

def sample (ψ : TwoCompState) : Channels :=
  (fun i => (ψ (i.val : Int)).1, fun i => (ψ (i.val : Int)).2)

def channelMass (v : Channels) : Q := gnorm (sumFinG v.1) + gnorm (sumFinG v.2)

/-- This explicit lift grants one scalar evolution on each component. Even distinct
    times and lengths for the components leave their two totals fixed. -/
theorem separate_cayley_keeps_mass (L₁ L₂ τ₁ τ₂ : Q) (v : Channels) :
    channelMass (cayleyStep (by decide) L₁ τ₁ v.1, cayleyStep (by decide) L₂ τ₂ v.2) =
      channelMass v := by
  simp only [channelMass, cayley_keeps_sum]

theorem sample_mass (ψ : TwoCompState) : channelMass (sample ψ) = zeroModeMass ψ := by
  unfold channelMass sample sumFinG sumFin zeroModeMass totals
  simp only [sumFinAux, gzero_add]
  rfl

/-- A dispatch on a specified channel is an additional control in the experiment. -/
def rowControl (side : Channel) (r : Fin 5) (v : Channels) : Channels :=
  let m := elemScaleMat 5 r (gneg gone)
  match side with
  | .upper => (matVec m v.1, v.2)
  | .lower => (v.1, matVec m v.2)

/-- Integer-site version of the same supplied addressing scheme. -/
def siteControl (side : Channel) (r : Fin 5) (ψ : TwoCompState) (x : Int) : G × G :=
  if x % 5 = (r.val : Int) then
    match side with
    | .upper => (gneg (ψ x).1, (ψ x).2)
    | .lower => ((ψ x).1, gneg (ψ x).2)
  else ψ x

private theorem minus_one_mul (z : G) : gmul (gneg gone) z = gneg z := by
  apply gaussian_ext <;> simp only [gneg, gone, gmul] <;> rat_ring

/-- Agreement on all ten coordinates, including sites and component untouched by the mask. -/
theorem row_control_matches (side : Channel) (r : Fin 5) (ψ : TwoCompState) :
    rowControl side r (sample ψ) = sample (siteControl side r ψ) := by
  have addr (i : Fin 5) : (i.val : Int) % 5 = (r.val : Int) ↔ i = r := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    constructor
    · intro h; exact Fin.ext (by omega)
    · intro h; rw [h]
  cases side <;> apply Prod.ext <;> funext i <;>
    by_cases hi : i = r <;>
    simp [rowControl, siteControl, sample, elemScale_action, addr, hi, minus_one_mul]

/-- Granting the named row primitive and its upper-channel dispatch gives an explicit
    two-walk-step, one-row-operation path to the exact ten-coordinate target. -/
theorem row0_prepares_flip :
    rowControl .upper 0 (sample (spinorWalk (spinorWalk (deltaSpinor 5)))) = sample flippedReturn :=
  row_control_matches .upper 0 returnState

/-- The wrong upper row also changes Z to 1201/625. One further forward reading
    discriminates it. Addressing the other component has a third value of Z. -/
theorem address_controls :
    zeroModeMass returnState = 1 ∧
    zeroModeMass (siteControl .upper 0 returnState) = (1201 / 625 : Q) ∧
    zeroModeMass (siteControl .upper 2 returnState) = (1201 / 625 : Q) ∧
    zeroModeMass (siteControl .lower 0 returnState) = (49 / 625 : Q) ∧
    siteMass (spinorWalk (siteControl .upper 0 returnState)) 1 = (1296 / 15625 : Q) ∧
    siteMass (spinorWalk (siteControl .upper 2 returnState)) 1 = (10512 / 15625 : Q) ∧
    siteMass (spinorWalk (siteControl .lower 0 returnState)) 1 = (1296 / 15625 : Q) := by
  decide +kernel

/-- Even choosing the two componentwise Cayley steps independently cannot prepare the
    proposed local flip from the checked return. -/
theorem no_separate_cayley_parameters (L₁ L₂ τ₁ τ₂ : Q) :
    (cayleyStep (by decide) L₁ τ₁ (sample returnState).1,
     cayleyStep (by decide) L₂ τ₂ (sample returnState).2) ≠ sample flippedReturn := by
  intro equal
  have h := separate_cayley_keeps_mass L₁ L₂ τ₁ τ₂ (sample returnState)
  rw [equal, sample_mass, sample_mass, flipped_witness.2.1, address_controls.1] at h
  exact (by decide +kernel : (1201 / 625 : Q) ≠ 1) h

/-- A site-only sign on both components and a misaddressed upper sign can each be
    diagnosed on this preparation. -/
theorem both_channels_control :
    let both := siteControl .lower 0 (siteControl .upper 0 returnState)
    zeroModeMass both = 1 ∧ siteMass (spinorWalk both) 1 = (10512 / 15625 : Q) := by
  decide +kernel

/-- Paths on the checked lattice. In addition to coin words this comparison grants
    independently parametrized Cayley evolutions on the two sampled components.
    The poststate of a Cayley letter must agree on all ten coordinates. -/
inductive MixedPath : TwoCompState → TwoCompState → Prop where
  | empty (ψ) : MixedPath ψ ψ
  | coin {s ψ : TwoCompState} (past : MixedPath s ψ) (period : PeriodFive ψ)
      (w : List CoinAction) : MixedPath s (WitnessedDifference.ScalarWalkIdentification.run coinAct w ψ)
  | cayley {s ψ φ : TwoCompState} (past : MixedPath s ψ) (L₁ L₂ τ₁ τ₂ : Q)
      (handoff : sample φ = (cayleyStep (by decide) L₁ τ₁ (sample ψ).1,
                            cayleyStep (by decide) L₂ τ₂ (sample ψ).2)) : MixedPath s φ

theorem mixed_path_conserves {s φ : TwoCompState} (path : MixedPath s φ) :
    zeroModeMass φ = zeroModeMass s := by
  induction path with
  | empty => rfl
  | coin _ period w ih => exact (coin_words_conserve w _ period).trans ih
  | cayley _ L₁ L₂ τ₁ τ₂ handoff ih =>
    rw [← sample_mass, handoff, separate_cayley_keeps_mass, sample_mass, ih]

theorem mixed_path_excludes_flip : ¬ MixedPath (deltaSpinor 5) flippedReturn := by
  intro path
  have h := mixed_path_conserves path
  rw [flipped_witness.1, flipped_witness.2.1] at h
  exact (by decide +kernel : (1201 / 625 : Q) ≠ 1) h

#print axioms lap_sum_zero
#print axioms cayley_keeps_sum
#print axioms elemScale_action
#print axioms separate_cayley_keeps_mass
#print axioms sample_mass
#print axioms row_control_matches
#print axioms row0_prepares_flip
#print axioms address_controls
#print axioms no_separate_cayley_parameters
#print axioms both_channels_control
#print axioms mixed_path_conserves
#print axioms mixed_path_excludes_flip

end WitnessedDifference.WalkSiteControl
