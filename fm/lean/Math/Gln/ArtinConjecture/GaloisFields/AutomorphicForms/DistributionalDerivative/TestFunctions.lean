import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DistributionalDerivative.ContinuousDerivative
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ApproximateIdentity.ProductInvariance
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Complex Topology MeasureTheory Metric Filter
open scoped ContDiff Classical
noncomputable section
namespace ArtinGaloisProofs.OneParameterDerivative
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGaloisProofs.SmoothL2Approximation
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

def al (μ : Measure (RamanujanSelberg.G k r)) (Sg : Finset (RamanujanSelberg.Pl k)) (N : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (g : RamanujanSelberg.G k r) : ℂ :=
  ((bumpTimesIndicator Sg N ρ hρ g / ∫ h, bumpTimesIndicator Sg N ρ hρ h ∂μ : ℝ) : ℂ)

theorem IsF_al (μ : Measure (RamanujanSelberg.G k r)) (Sg : Finset (RamanujanSelberg.Pl k)) (N : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    IsCongruenceTestFunction Sg N (al μ Sg N ρ hρ) :=
  ⟨fun z => ((Phi (k := k) (r := r) ρ hρ z / ∫ h, bumpTimesIndicator Sg N ρ hρ h ∂μ : ℝ) : ℂ),
    Complex.ofRealCLM.contDiff.comp ((contDiff_archimedeanBump ρ hρ).div_const _), fun g => by
      simp only [al, bumpTimesIndicator, congruenceIndicator, Set.indicator]
      split_ifs <;> simp⟩

theorem al_ne {μ : Measure (RamanujanSelberg.G k r)} {Sg : Finset (RamanujanSelberg.Pl k)} {N : ℕ} {ρ : ℝ} {hρ : 0 < ρ} {g : RamanujanSelberg.G k r}
    (h : al μ Sg N ρ hρ g ≠ 0) : g ∈ Bd Sg N ρ :=
  mem_bounded_of_congruenceBump_ne_zero (hρ := hρ) fun (h0 : bumpTimesIndicator Sg N ρ hρ g = 0) => h (by simp [al, h0])

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem hasCompactSupport_al (μ : Measure (RamanujanSelberg.G k r)) (Sg : Finset (RamanujanSelberg.Pl k)) {N : ℕ} (hN : 0 < N) (ρ : ℝ) (hρ : 0 < ρ) :
    HasCompactSupport (al μ Sg N ρ hρ) :=
  HasCompactSupport.intro (Bd_cpt Sg N hN ρ) fun g hg => by by_contra h; exact hg (al_ne h)

theorem continuous_normalizedBump (μ : Measure (RamanujanSelberg.G k r)) (Sg : Finset (RamanujanSelberg.Pl k)) {N : ℕ} (hN : 0 < N) (ρ : ℝ) (hρ : 0 < ρ) :
    Continuous (al μ Sg N ρ hρ) :=
  Complex.continuous_ofReal.comp ((continuous_congruenceBump Sg N hN ρ hρ).div_const _)

theorem integral_congruenceBump_pos (μ : Measure (RamanujanSelberg.G k r)) [μ.IsHaarMeasure] (Sg : Finset (RamanujanSelberg.Pl k)) {N : ℕ} (hN : 0 < N) (ρ : ℝ)
    (hρ : 0 < ρ) : 0 < ∫ h, bumpTimesIndicator Sg N ρ hρ h ∂μ :=
  (continuous_congruenceBump Sg N hN ρ hρ).integral_pos_of_hasCompactSupport_nonneg_nonzero (hasCompactSupport_aF Sg N hN ρ hρ)
    (congruenceBump_nonneg Sg N ρ hρ) (x := 1) (by rw [aF_apply_one]; exact one_ne_zero)

theorem integral_normalizedBump (μ : Measure (RamanujanSelberg.G k r)) [μ.IsHaarMeasure] (Sg : Finset (RamanujanSelberg.Pl k)) {N : ℕ} (hN : 0 < N) (ρ : ℝ)
    (hρ : 0 < ρ) : ∫ h, al μ Sg N ρ hρ h ∂μ = 1 := by
  show ∫ h, ((bumpTimesIndicator Sg N ρ hρ h / ∫ h, bumpTimesIndicator Sg N ρ hρ h ∂μ : ℝ) : ℂ) ∂μ = 1
  rw [integral_complex_ofReal, integral_div, div_self (integral_congruenceBump_pos μ Sg hN ρ hρ).ne', Complex.ofReal_one]

theorem integral_norm_al_eq_one (μ : Measure (RamanujanSelberg.G k r)) [μ.IsHaarMeasure] (Sg : Finset (RamanujanSelberg.Pl k)) {N : ℕ} (hN : 0 < N) (ρ : ℝ)
    (hρ : 0 < ρ) : ∫ h, ‖al μ Sg N ρ hρ h‖ ∂μ = 1 := by
  have e : (fun h => ‖al μ Sg N ρ hρ h‖) = fun h => bumpTimesIndicator Sg N ρ hρ h / ∫ h, bumpTimesIndicator Sg N ρ hρ h ∂μ := by
    funext h
    rw [al, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (congruenceBump_nonneg Sg N ρ hρ h) (integral_congruenceBump_pos μ Sg hN ρ hρ).le)]
  rw [e, integral_div, div_self (integral_congruenceBump_pos μ Sg hN ρ hρ).ne']

theorem contDiff_archTupleMul_pair (P Q : ArchimedeanMatrixTuple k r) : ContDiff ℝ ∞ fun z : ArchimedeanMatrixTuple k r × ArchimedeanMatrixTuple k r => (archTupleMul z.1 P, archTupleMul Q z.2) := by
  refine ContDiff.prodMk ?_ ?_
  · refine contDiff_pi.2 fun w => contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
    simp only [archTupleMul]
    refine ContDiff.sum fun l _ => ContDiff.mul ?_ contDiff_const
    exact (contDiff_apply ℝ ℂ l).comp ((contDiff_apply ℝ _ i).comp ((contDiff_apply ℝ _ w).comp contDiff_fst))
  · refine contDiff_pi.2 fun w => contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
    simp only [archTupleMul]
    refine ContDiff.sum fun l _ => ContDiff.mul contDiff_const ?_
    exact (contDiff_apply ℝ ℂ j).comp ((contDiff_apply ℝ _ l).comp ((contDiff_apply ℝ _ w).comp contDiff_snd))

theorem archimedeanCoordinates_mul (g h : RamanujanSelberg.G k r) : ArchimedeanCoordinates (g * h) = archTupleMul (ArchimedeanCoordinates g) (ArchimedeanCoordinates h) := by
  funext w i j; rw [Ac_mul]; rfl

theorem isCongruenceTestFunction_translate {Sg : Finset (RamanujanSelberg.Pl k)} {N : ℕ} (hN : 0 < N) {f : RamanujanSelberg.G k r → ℂ} (hf : IsCongruenceTestFunction Sg N f)
    (w : InfinitePlace k) (M : GL (Fin r) ℂ) : IsCongruenceTestFunction Sg N (fun h => f (h * complexPlaceInclusion₂ w M)) := by
  obtain ⟨Φ, hΦ, e⟩ := hf
  refine ⟨fun z => Φ (archTupleMul z.1 (ArchimedeanCoordinates (complexPlaceInclusion₂ w M)), archTupleMul (ArchimedeanCoordinates (complexPlaceInclusion₂ w M)⁻¹) z.2), hΦ.comp (contDiff_archTupleMul_pair _ _), fun g => ?_⟩
  show f (g * complexPlaceInclusion₂ w M) = _
  rw [e, (isArchInvariantContinuous_congruenceIndicator Sg N hN).2 g w M, mul_inv_rev, archimedeanCoordinates_mul, archimedeanCoordinates_mul]

theorem tr_cpt {f : RamanujanSelberg.G k r → ℂ} (hf : HasCompactSupport f) (c : RamanujanSelberg.G k r) :
    HasCompactSupport (fun h => f (h * c)) :=
  hf.comp_homeomorph (Homeomorph.mulRight c)

theorem testFunction_lieDerivative {Sg : Finset (RamanujanSelberg.Pl k)} {N : ℕ} (hN : 0 < N) {f : RamanujanSelberg.G k r → ℂ} (hf : IsCongruenceTestFunction Sg N f)
    (hc : HasCompactSupport f) (a : LieAlgebraBasisIndex k r) : IsAdelicTestFunction₂ Sg (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X f) := by
  obtain ⟨f', hf', hd⟩ := exists_isSmoothInCoordinates_hasDerivAt (isArchInvariantContinuous_congruenceIndicator Sg N hN) hf a
  have e : RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X f = f' := funext fun y => (hd y).deriv
  have hs : HasCompactSupport (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X f) :=
    hc.mono' fun y hy => by
      by_contra h
      exact hy (lie_supp f a y h)
  rw [e] at hs ⊢
  exact testFunction_of_isCongruenceTestFunction hN hf' hs

end ArtinGaloisProofs.OneParameterDerivative
