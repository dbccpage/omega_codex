import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.TateFunctionalEquation

open MeasureTheory Set Matrix SchwartzMap GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.GodementJacquet
open scoped ENNReal NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.TateRankOneMatrixForm

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

def c (t : 𝕜) : Mx 1 𝕜 := fun _ _ => t

theorem c_eq (x : Mx 1 𝕜) : c (x 0 0) = x := by
  funext a b; rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; rfl

theorem int_c (μ : Measure 𝕜) [SigmaFinite μ] (G : Mx 1 𝕜 → ℂ) :
    ∫ x, G x ∂muM μ 1 1 = ∫ t, G (c t) ∂μ := by
  have h1 := measurePreserving_funUnique (Measure.pi fun _ : Fin 1 => μ) (Fin 1)
  have h2 := measurePreserving_funUnique μ (Fin 1)
  have h := (h2.comp h1).integral_comp
    ((MeasurableEquiv.funUnique (Fin 1) 𝕜).measurableEmbedding.comp
      (MeasurableEquiv.funUnique (Fin 1) (Fin 1 → 𝕜)).measurableEmbedding) (fun t => G (c t))
  rw [← h]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  exact congrArg G (c_eq x).symm

def ScalarToMatrixOneEquiv : 𝕜 ≃L[ℝ] Mx 1 𝕜 :=
  ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ (Fin 1 → 𝕜)).trans
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ 𝕜)).symm

theorem Lc_eq (t : 𝕜) : ScalarToMatrixOneEquiv t = c t := by
  rw [ScalarToMatrixOneEquiv, ContinuousLinearEquiv.symm_apply_eq]; rfl

def ScalarSchwartzOfMatrixOne (Ψ : 𝓢(Mx 1 𝕜, ℂ)) : 𝓢(𝕜, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ ScalarToMatrixOneEquiv Ψ

theorem rankOneSchwartz_apply (Ψ : 𝓢(Mx 1 𝕜, ℂ)) (t : 𝕜) : ScalarSchwartzOfMatrixOne Ψ t = Ψ (c t) := by
  rw [← Lc_eq]; rfl

theorem detUnit_fin_one_val (x : GL (Fin 1) 𝕜) : (dt x).val = x.val 0 0 := by
  rw [dt, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_one]

theorem det_c (t : 𝕜) : (of (c t)).det = t := by
  rw [Matrix.det_fin_one]; rfl

theorem glIntegral_fin_one_eq_unitsIntegral (μ : Measure 𝕜) [SigmaFinite μ] (F : GL (Fin 1) 𝕜 → ℂ) (k : 𝕜ˣ → ℂ)
    (h : ∀ x, F x = k (dt x)) : GeneralLinearIntegral μ F = UnitsIntegral μ k := by
  rw [GeneralLinearIntegral, UnitsIntegral, int_c]
  congr 1; funext t
  rw [det_c, pow_one]
  congr 1
  by_cases ht : t = 0
  · rw [dif_pos ht, ex0, dif_neg]
    rw [Matrix.isUnit_iff_isUnit_det, det_c, ht]; exact not_isUnit_zero
  · have hu : IsUnit (of (c t)) := by
      rw [Matrix.isUnit_iff_isUnit_det, det_c]; exact isUnit_iff_ne_zero.2 ht
    rw [dif_neg ht, ex0, dif_pos hu, h]
    congr 1
    apply Units.ext
    rw [detUnit_fin_one_val]; rfl

theorem matrixFourier_fin_one_eq_fourier (μ : Measure 𝕜) [SigmaFinite μ] (Ψ : 𝓢(Mx 1 𝕜, ℂ)) (y : Mx 1 𝕜) :
    MatrixFourierTransform₂ μ Ψ y = F1 μ (ScalarSchwartzOfMatrixOne Ψ) (y 0 0) := by
  rw [MatrixFourierTransform₂, F1, int_c]
  congr 1; funext t
  rw [rankOneSchwartz_apply, Matrix.trace_fin_one, Matrix.mul_apply, Fin.sum_univ_one]; rfl

theorem main : St_tw → TateWeakFunctionalEquation := by
  intro h 𝕜 _ _ _ μ hμ i a Ψ g
  have := hμ.1
  rw [glIntegral_fin_one_eq_unitsIntegral μ _ (fun t => ScalarSchwartzOfMatrixOne Ψ t.val * leftFactorKernel i (a * t)), glIntegral_fin_one_eq_unitsIntegral μ _ (fun t => F1 μ (ScalarSchwartzOfMatrixOne Ψ) t.val * rightFactorKernel i (a / t) * md t.val)]
  · exact h 𝕜 μ hμ i a (ScalarSchwartzOfMatrixOne Ψ)
  · intro y
    have e : (((1 : ℕ) : ℝ) + 1) / 2 = 1 := by norm_num
    rw [e, Real.rpow_one, mul_one, detUnit_fin_one_val]
    exact congrArg (fun z => z * rightFactorKernel i (a / dt y) * (md (y.val 0 0) : ℂ)) (matrixFourier_fin_one_eq_fourier μ Ψ y.val)
  · intro x
    have e : (((1 : ℕ) : ℝ) - 1) / 2 = 0 := by norm_num
    rw [e, Real.rpow_zero, mul_one, Complex.ofReal_one, mul_one, rankOneSchwartz_apply, detUnit_fin_one_val]
    exact congrArg (fun z => Ψ z * leftFactorKernel i (a * dt x)) (c_eq x.val).symm

end GeneralLinearForms.Proofs₂.TateRankOneMatrixForm
