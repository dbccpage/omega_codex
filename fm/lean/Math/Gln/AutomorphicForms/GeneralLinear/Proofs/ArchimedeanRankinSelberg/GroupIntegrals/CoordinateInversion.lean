import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Continuation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GroupIntegralTransposeInverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

variable {r : ℕ}

def ps (t : Fin r → ℝ) : Fin r → ℝ := fun i => (t i)⁻¹
def InversionJacobian (t : Fin r → ℝ) : ℝ := ∏ i, (t i ^ 2)⁻¹
def NonzeroCoordinateSet₂ (r : ℕ) : Set (Fin r → ℝ) := {t | ∀ i, t i ≠ 0}
def fd (t : Fin r → ℝ) : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) := (Matrix.toLin' (Matrix.diagonal fun i => -(t i ^ 2)⁻¹)).toContinuousLinearMap

theorem ps_ps (t : Fin r → ℝ) : ps (ps t) = t := by funext i; simp [ps]
theorem ps_meas : Measurable (ps : (Fin r → ℝ) → Fin r → ℝ) := measurable_pi_lambda fun i => (measurable_pi_apply i).inv
theorem measurable_Jr : Measurable (InversionJacobian : (Fin r → ℝ) → ℝ) := Finset.measurable_prod _ fun i _ => ((measurable_pi_apply i).pow_const 2).inv
theorem Jr_nonneg (t : Fin r → ℝ) : 0 ≤ InversionJacobian t := Finset.prod_nonneg fun i _ => by positivity
theorem measurableSet_SS₂ : MeasurableSet (NonzeroCoordinateSet₂ r) := by
  have : NonzeroCoordinateSet₂ r = ⋂ i, {t : Fin r → ℝ | t i ≠ 0} := by ext t; simp [NonzeroCoordinateSet₂]
  rw [this]
  exact MeasurableSet.iInter fun i => (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).compl

theorem fd_det (t : Fin r → ℝ) : |(fd t).det| = InversionJacobian t := by
  have : (fd t).det = ∏ i, -(t i ^ 2)⁻¹ := by
    unfold fd ContinuousLinearMap.det
    rw [LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin', Matrix.det_diagonal]
  rw [this, Finset.abs_prod, InversionJacobian]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [abs_neg, abs_of_nonneg (by positivity)]

theorem ps_fd (t : Fin r → ℝ) (ht : t ∈ NonzeroCoordinateSet₂ r) : HasFDerivAt ps (fd t) t := by
  rw [hasFDerivAt_pi']
  intro i
  have h0 : HasFDerivAt (fun f : Fin r → ℝ => f i) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i) t := hasFDerivAt_apply i t
  have h1 := HasFDerivAt.comp (g := fun y : ℝ => y⁻¹) t (hasDerivAt_inv (ht i)).hasFDerivAt h0
  have e : ContinuousLinearMap.proj i ∘SL fd t = ContinuousLinearMap.toSpanSingleton ℝ (-(t i ^ 2)⁻¹) ∘SL ContinuousLinearMap.proj i := by
    ext v
    simp [fd, Matrix.toLin'_apply, Matrix.mulVec_diagonal, mul_comm]
  rw [e]
  exact h1

theorem ps_img : ps '' NonzeroCoordinateSet₂ r = NonzeroCoordinateSet₂ r := by
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩ i
    exact inv_ne_zero (hs i)
  · intro ht
    exact ⟨ps t, fun i => inv_ne_zero (ht i), ps_ps t⟩

theorem ae_mem_SS (μ : Measure ℝ) [μ.IsAddHaarMeasure] : ∀ᵐ t ∂(Measure.pi fun _ : Fin r => μ), t ∈ NonzeroCoordinateSet₂ r := by
  have : ∀ i : Fin r, ∀ᵐ t ∂(Measure.pi fun _ : Fin r => μ), t i ≠ 0 := fun i => by
    have := Measure.pi_hyperplane (fun _ : Fin r => μ) i (0 : ℝ)
    exact measure_eq_zero_iff_ae_notMem.1 this
  exact ae_all_iff.2 this

theorem mapA (μ : Measure ℝ) [μ.IsAddHaarMeasure] :
    ((Measure.pi fun _ : Fin r => μ).withDensity fun t => ENNReal.ofReal (InversionJacobian t)).map ps = Measure.pi fun _ : Fin r => μ := by
  ext A hA
  rw [Measure.map_apply ps_meas hA, withDensity_apply _ (ps_meas hA)]
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (Measure.pi fun _ : Fin r => μ) measurableSet_SS₂
    (fun t ht => (ps_fd t ht).hasFDerivWithinAt) (fun a _ b _ hab => by rw [← ps_ps a, hab, ps_ps]) (A.indicator 1)
  rw [ps_img, Measure.restrict_eq_self_of_ae_mem (ae_mem_SS μ), lintegral_indicator_one hA] at h
  rw [h, ← lintegral_indicator (ps_meas hA)]
  congr 1; funext t
  rw [fd_det]
  by_cases ht : ps t ∈ A
  · rw [Set.indicator_of_mem (show t ∈ ps ⁻¹' A from ht), Set.indicator_of_mem ht]; simp
  · rw [Set.indicator_of_notMem (show t ∉ ps ⁻¹' A from ht), Set.indicator_of_notMem ht]; simp

theorem map_pi_comp_rev (μ : Measure ℝ) [SigmaFinite μ] : (Measure.pi fun _ : Fin r => μ).map (fun t i => t (Fin.rev i)) = Measure.pi fun _ : Fin r => μ := by
  have h := measurePreserving_piCongrLeft (fun _ : Fin r => μ) Fin.revPerm
  have e : (MeasurableEquiv.piCongrLeft (fun _ : Fin r => ℝ) Fin.revPerm : (Fin r → ℝ) → Fin r → ℝ) = fun t i => t (Fin.rev i) := by
    funext t i
    have := Equiv.piCongrLeft_apply_apply (fun _ : Fin r => ℝ) Fin.revPerm t (Fin.rev i)
    rw [MeasurableEquiv.coe_piCongrLeft]
    simpa using this
  rw [← e]
  exact h.map_eq

end GeneralLinearForms.Proofs₂.GroupIntegralTransposeInverse
