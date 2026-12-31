import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Reduction.ValuationRing

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.NagataSubstitution

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] (ε : NNReal)
  {g : ℕ} (r : ℝ) [hr : Fact (∀ i : Fin g, 0 < (fun _ : Fin g => r) i)]
  (a : C') (ha : ‖a‖ = r) [Fact ((ε : ℝ) < 1)] (hε : 0 < ε)

def gaussFractionNum (x : gaussValuationSubring (C' := C') (fun _ : Fin g => r)) : tatePowerBounded (C' := C') (g := g) r :=
  Classical.choose (exists_tatePowerBounded_rep_of_norm_le_one r a ha x.1 x.2)

def gaussFractionDenom (x : gaussValuationSubring (C' := C') (fun _ : Fin g => r)) : tatePowerBounded (C' := C') (g := g) r :=
  Classical.choose (Classical.choose_spec (exists_tatePowerBounded_rep_of_norm_le_one r a ha x.1 x.2))

theorem gaussFractionDenom_norm (x : gaussValuationSubring (C' := C') (fun _ : Fin g => r)) :
    ‖algebraMap _ (tateGaussField C' g (fun _ : Fin g => r)) (gaussFractionDenom r a ha x : polyradiusTateAlgebra C' g (fun _ : Fin g => r))‖ = 1 :=
  (Classical.choose_spec (Classical.choose_spec (exists_tatePowerBounded_rep_of_norm_le_one r a ha x.1 x.2))).1

theorem gaussFractionNum_eq (x : gaussValuationSubring (C' := C') (fun _ : Fin g => r)) :
    algebraMap _ (tateGaussField C' g (fun _ : Fin g => r)) (gaussFractionNum r a ha x : polyradiusTateAlgebra C' g (fun _ : Fin g => r)) =
      x.1 * algebraMap _ _ (gaussFractionDenom r a ha x : polyradiusTateAlgebra C' g (fun _ : Fin g => r)) :=
  (Classical.choose_spec (Classical.choose_spec (exists_tatePowerBounded_rep_of_norm_le_one r a ha x.1 x.2))).2

def gaussReductionFun (x : gaussValuationSubring (C' := C') (fun _ : Fin g => r)) : contentOneLocalization (unitBallModSmall C' ε) g :=
  IsLocalization.mk' (contentOneLocalization (unitBallModSmall C' ε) g) (tateReductionHom ε r a ha hε (gaussFractionNum r a ha x))
    (⟨_, tatePowerBounded_reduction_content ε r a ha hε _ (gaussFractionDenom_norm r a ha x)⟩ : contentOneSubmonoid (unitBallModSmall C' ε) g)

theorem gaussReductionFun_eq (x : gaussValuationSubring (C' := C') (fun _ : Fin g => r)) (u v : tatePowerBounded (C' := C') (g := g) r)
    (hv : ‖algebraMap _ (tateGaussField C' g (fun _ : Fin g => r)) (v : polyradiusTateAlgebra C' g (fun _ : Fin g => r))‖ = 1)
    (h : algebraMap _ (tateGaussField C' g (fun _ : Fin g => r)) (u : polyradiusTateAlgebra C' g (fun _ : Fin g => r)) =
      x.1 * algebraMap _ _ (v : polyradiusTateAlgebra C' g (fun _ : Fin g => r))) :
    gaussReductionFun ε r a ha hε x = IsLocalization.mk' (contentOneLocalization (unitBallModSmall C' ε) g) (tateReductionHom ε r a ha hε u)
      (⟨_, tatePowerBounded_reduction_content ε r a ha hε v hv⟩ : contentOneSubmonoid (unitBallModSmall C' ε) g) := by
  unfold gaussReductionFun
  exact tatePowerBounded_reduction_aux ε r a ha hε _ _ u v (gaussFractionDenom_norm r a ha x) hv (by rw [gaussFractionNum_eq r a ha x, h]; ring)

theorem tatePowerBounded_localization_mul_aux (v v' : tatePowerBounded (C' := C') (g := g) r)
    (hv : ‖algebraMap _ (tateGaussField C' g (fun _ : Fin g => r)) (v : polyradiusTateAlgebra C' g (fun _ : Fin g => r))‖ = 1)
    (hv' : ‖algebraMap _ (tateGaussField C' g (fun _ : Fin g => r)) (v' : polyradiusTateAlgebra C' g (fun _ : Fin g => r))‖ = 1) :
    ‖algebraMap _ (tateGaussField C' g (fun _ : Fin g => r)) ((v * v' : tatePowerBounded (C' := C') (g := g) r) :
      polyradiusTateAlgebra C' g (fun _ : Fin g => r))‖ = 1 := by
  rw [Subring.coe_mul, map_mul, norm_mul, hv, hv', mul_one]

def gaussReductionHom : gaussValuationSubring (C' := C') (fun _ : Fin g => r) →+* contentOneLocalization (unitBallModSmall C' ε) g where
  toFun := gaussReductionFun ε r a ha hε
  map_one' := by
    rw [gaussReductionFun_eq ε r a ha hε 1 1 1 (by simp) (by simp)]
    exact IsLocalization.mk'_self' (contentOneLocalization (unitBallModSmall C' ε) g)
  map_mul' x y := by
    have h1 := gaussFractionDenom_norm r a ha x; have h2 := gaussFractionDenom_norm r a ha y
    rw [gaussReductionFun_eq ε r a ha hε (x * y) (gaussFractionNum r a ha x * gaussFractionNum r a ha y)
      (gaussFractionDenom r a ha x * gaussFractionDenom r a ha y) (tatePowerBounded_localization_mul_aux r _ _ h1 h2)
      (by simp only [Subring.coe_mul, map_mul, MulMemClass.coe_mul, gaussFractionNum_eq r a ha x,
        gaussFractionNum_eq r a ha y]; ring)]
    unfold gaussReductionFun
    rw [← IsLocalization.mk'_mul]
    congr 1
    · exact map_mul _ _ _
    · ext1; exact map_mul _ _ _
  map_zero' := by
    rw [gaussReductionFun_eq ε r a ha hε 0 0 1 (by simp) (by simp), map_zero, IsLocalization.mk'_zero]
  map_add' x y := by
    have h1 := gaussFractionDenom_norm r a ha x; have h2 := gaussFractionDenom_norm r a ha y
    rw [gaussReductionFun_eq ε r a ha hε (x + y) (gaussFractionNum r a ha x * gaussFractionDenom r a ha y + gaussFractionNum r a ha y * gaussFractionDenom r a ha x)
      (gaussFractionDenom r a ha x * gaussFractionDenom r a ha y) (tatePowerBounded_localization_mul_aux r _ _ h1 h2)
      (by simp only [Subring.coe_mul, Subring.coe_add, map_mul, map_add, AddMemClass.coe_add,
        gaussFractionNum_eq r a ha x, gaussFractionNum_eq r a ha y]; ring)]
    unfold gaussReductionFun
    rw [← IsLocalization.mk'_add]
    congr 1
    · rw [map_add, map_mul, map_mul]
    · ext1; exact map_mul _ _ _

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
