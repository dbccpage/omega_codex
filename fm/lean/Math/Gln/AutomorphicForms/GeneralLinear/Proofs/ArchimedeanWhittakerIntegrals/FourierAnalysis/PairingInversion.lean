import Mathlib

open Filter Complex MeasureTheory Set SchwartzMap
open scoped FourierTransform RealInnerProductSpace

noncomputable section
namespace GeneralLinearForms.Proofs₂.HaarFourierPairingInversion

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]

lemma haar_eq_map (L : E ≃L[ℝ] V) (ν : Measure V) [ν.IsAddHaarMeasure]
    (hG : ∫ x, Real.exp (-Real.pi * ‖L.symm x‖ ^ 2) ∂ν = 1) : ν = (volume : Measure E).map L := by
  haveI : FiniteDimensional ℝ V := L.toLinearEquiv.finiteDimensional
  haveI : ((volume : Measure E).map L).IsAddHaarMeasure := L.isAddHaarMeasure_map _
  have h := Measure.isAddLeftInvariant_eq_smul ν ((volume : Measure E).map L)
  set c := ν.addHaarScalarFactor ((volume : Measure E).map L)
  have h1 : ∫ x, Real.exp (-Real.pi * ‖L.symm x‖ ^ 2) ∂((volume : Measure E).map L) = 1 := by
    have := integral_map_equiv (μ := (volume : Measure E)) L.toHomeomorph.toMeasurableEquiv
      (fun x => Real.exp (-Real.pi * ‖L.symm x‖ ^ 2))
    have e : (volume : Measure E).map L.toHomeomorph.toMeasurableEquiv = (volume : Measure E).map L := rfl
    rw [e] at this
    rw [this]
    have h2 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) Real.pi_pos
    rw [div_self Real.pi_ne_zero, Real.one_rpow] at h2
    simpa using h2
  rw [h, integral_smul_nnreal_measure, h1] at hG
  have hc : c = 1 := by
    have : (c : ℝ) = 1 := by simpa [NNReal.smul_def] using hG
    exact_mod_cast this
  rw [h, hc, one_smul]

theorem fourier_pair (L : E ≃L[ℝ] V) (A : E ≃ₗᵢ[ℝ] E) (hAA : ∀ w, A (A w) = w) (e : V → V → ℂ)
    (he : ∀ u v, e (L u) (L v) = Complex.exp ((2 * Real.pi * ⟪u, A v⟫ : ℝ) * I))
    (ν : Measure V) [ν.IsAddHaarMeasure]
    (hG : ∫ x, Real.exp (-Real.pi * ‖L.symm x‖ ^ 2) ∂ν = 1) (Ψ : 𝓢(V, ℂ)) :
    ∃ Ψ' : 𝓢(V, ℂ), (∀ y, Ψ' y = ∫ x, Ψ x * e x y ∂ν) ∧ ∀ x, ∫ y, Ψ' y * e y x ∂ν = Ψ (-x) := by
  have hν := haar_eq_map L ν hG
  have cv : ∀ f : V → ℂ, ∫ x, f x ∂ν = ∫ u : E, f (L u) := by
    intro f
    rw [hν]
    exact integral_map_equiv (μ := (volume : Measure E)) L.toHomeomorph.toMeasurableEquiv f
  set g : 𝓢(E, ℂ) := compCLMOfContinuousLinearEquiv ℂ L Ψ with hg
  set h : 𝓢(E, ℂ) := compCLMOfContinuousLinearEquiv ℂ A.toContinuousLinearEquiv (𝓕⁻ g) with hh
  have key : ∀ (f : 𝓢(E, ℂ)) (y : V), ∫ u : E, f u * e (L u) y = (𝓕⁻ f) (A (L.symm y)) := by
    intro f y
    rw [fourierInv_coe, Real.fourierInv_eq']
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have := he u (L.symm y)
    rw [L.apply_symm_apply] at this
    simp only [this, smul_eq_mul]
    rw [mul_comm]
  refine ⟨compCLMOfContinuousLinearEquiv ℂ L.symm h, fun y => ?_, fun x => ?_⟩
  · rw [cv]
    exact (key g y).symm
  · rw [cv]
    have e1 : ∀ u : E, (compCLMOfContinuousLinearEquiv ℂ L.symm h) (L u) = h u := by
      intro u; simp [compCLMOfContinuousLinearEquiv_apply]
    simp only [e1]
    rw [key h x]
    have e2 : (𝓕⁻ h) (A (L.symm x)) = (𝓕⁻ (𝓕⁻ g)) (A (A (L.symm x))) := by
      rw [fourierInv_coe, fourierInv_coe (𝓕⁻ g)]
      exact Real.fourierInv_comp_linearIsometry A _ _
    rw [e2, hAA, fourierInv_coe, Real.fourierInv_eq_fourier_neg, ← fourier_coe,
      FourierTransform.fourier_fourierInv_eq]
    simp [hg, compCLMOfContinuousLinearEquiv_apply]

end GeneralLinearForms.Proofs₂.HaarFourierPairingInversion
