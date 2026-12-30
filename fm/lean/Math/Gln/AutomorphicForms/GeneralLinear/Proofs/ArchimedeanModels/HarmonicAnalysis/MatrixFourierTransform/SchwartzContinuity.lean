import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.GlobalGodementJacquet
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.FourierAnalysis.MatrixTransform
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.HarmonicAnalysis.MatrixFourierTransform.SchwartzCutoff

open Filter Complex Matrix MeasureTheory Set SchwartzMap Topology
open scoped FourierTransform RealInnerProductSpace

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixFourierSchwartzContinuity

section pure
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem fourier_clm (L : E ≃L[ℝ] V) (A : E ≃ₗᵢ[ℝ] E) (e : V → V → ℂ)
    (he : ∀ u v, e (L u) (L v) = Complex.exp ((2 * Real.pi * ⟪u, A v⟫ : ℝ) * I))
    (ν : Measure V) [ν.IsAddHaarMeasure]
    (hG : ∫ x, Real.exp (-Real.pi * ‖L.symm x‖ ^ 2) ∂ν = 1) :
    ∃ T : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ), ∀ Ψ y, T Ψ y = ∫ x, Ψ x * e x y ∂ν := by
  have hν := GeneralLinearForms.Proofs₂.HaarFourierPairingInversion.haar_eq_map L ν hG
  have cv : ∀ f : V → ℂ, ∫ x, f x ∂ν = ∫ u : E, f (L u) := by
    intro f
    rw [hν]
    exact integral_map_equiv (μ := (volume : Measure E)) L.toHomeomorph.toMeasurableEquiv f
  have key : ∀ (f : 𝓢(E, ℂ)) (y : V), ∫ u : E, f u * e (L u) y = (𝓕⁻ f) (A (L.symm y)) := by
    intro f y
    rw [fourierInv_coe, Real.fourierInv_eq']
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have := he u (L.symm y)
    rw [L.apply_symm_apply] at this
    simp only [this, smul_eq_mul]
    rw [mul_comm]
  refine ⟨(compCLMOfContinuousLinearEquiv ℂ L.symm) ∘L
    (compCLMOfContinuousLinearEquiv ℂ A.toContinuousLinearEquiv) ∘L
    (FourierTransform.fourierInvCLM ℂ 𝓢(E, ℂ)) ∘L (compCLMOfContinuousLinearEquiv ℂ L), fun Ψ y => ?_⟩
  rw [cv]
  exact (key (compCLMOfContinuousLinearEquiv ℂ L Ψ) y).symm

omit [MeasurableSpace V] [BorelSpace V] in
lemma bd_of_tendsto {F : ℕ → 𝓢(V, ℂ)} {G : 𝓢(V, ℂ)} (h : Tendsto F atTop (𝓝 G)) (P : ℕ) (ε : ℝ)
    (hε : 0 < ε) : ∃ m₀, ∀ m ≥ m₀, ∀ x, ‖F m x - G x‖ * (1 + ‖x‖) ^ P ≤ ε := by
  rw [(schwartz_withSeminorms ℂ V ℂ).tendsto_nhds_atTop] at h
  have hd : 0 < ε / 2 ^ (P + 1) := by positivity
  obtain ⟨m1, h1⟩ := h (0, 0) _ hd
  obtain ⟨m2, h2⟩ := h (P, 0) _ hd
  refine ⟨max m1 m2, fun m hm x => ?_⟩
  have a1 : ‖F m x - G x‖ ≤ ε / 2 ^ (P + 1) :=
    (SchwartzMap.norm_le_seminorm ℂ (F m - G) x).trans (h1 m (le_of_max_le_left hm)).le
  have a2 : ‖x‖ ^ P * ‖F m x - G x‖ ≤ ε / 2 ^ (P + 1) :=
    (SchwartzMap.norm_pow_mul_le_seminorm ℂ (F m - G) P x).trans (h2 m (le_of_max_le_right hm)).le
  have a3 : (1 + ‖x‖) ^ P ≤ 2 ^ P * (1 + ‖x‖ ^ P) := by
    have hx := norm_nonneg x
    rcases le_total ‖x‖ 1 with h | h
    · calc (1 + ‖x‖) ^ P ≤ 2 ^ P := pow_le_pow_left₀ (by positivity) (by linarith) P
        _ ≤ 2 ^ P * (1 + ‖x‖ ^ P) := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hx P])
    · calc (1 + ‖x‖) ^ P ≤ (2 * ‖x‖) ^ P := pow_le_pow_left₀ (by positivity) (by linarith) P
        _ = 2 ^ P * ‖x‖ ^ P := mul_pow _ _ _
        _ ≤ 2 ^ P * (1 + ‖x‖ ^ P) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc ‖F m x - G x‖ * (1 + ‖x‖) ^ P ≤ ‖F m x - G x‖ * (2 ^ P * (1 + ‖x‖ ^ P)) :=
        mul_le_mul_of_nonneg_left a3 (norm_nonneg _)
    _ = 2 ^ P * (‖F m x - G x‖ + ‖x‖ ^ P * ‖F m x - G x‖) := by ring
    _ ≤ 2 ^ P * (ε / 2 ^ (P + 1) + ε / 2 ^ (P + 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add a1 a2) (by positivity)
    _ = ε := by field_simp; ring

omit [MeasurableSpace V] [BorelSpace V] in
lemma Th_tendsto [FiniteDimensional ℝ V] (Ψ : 𝓢(V, ℂ)) : Tendsto (SchwartzCutoff Ψ) atTop (𝓝 Ψ) := by
  rw [(schwartz_withSeminorms ℂ V ℂ).tendsto_nhds_atTop]
  rintro ⟨k, j⟩ ε hε
  obtain ⟨C, hC, h⟩ := Th_semi Ψ k j
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  refine ⟨N, fun m hm => (h m).trans_lt ?_⟩
  have hm' : (N : ℝ) ≤ m := by exact_mod_cast hm
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at hN
  nlinarith

end pure

open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.MatrixFourierTransform₃

theorem main : ArchimedeanWhittakerIntegrals.MatrixSchwartzFourierInversion → St_cof := by
  intro _ 𝕜 _ _ _ μ h n Ψ
  have := h.1
  have s1 : SigmaFinite μ := inferInstance
  have j1 : (Measure.pi fun _ : Fin n => μ).IsAddHaarMeasure := inferInstance
  have : (muM μ n n).IsAddHaarMeasure := by unfold muM; infer_instance
  have hg := gauss (n := n) μ h
  have hp : ∀ u v : RealEuclideanCoordinates 𝕜 (Fin n × Fin n), (fun x y : Mx n 𝕜 => ek (of x * of y).trace) (EuclideanToMatrixEquiv u) (EuclideanToMatrixEquiv v) =
      Complex.exp ((2 * Real.pi * ⟪u, ConjTransposeIsometry v⟫ : ℝ) * I) := fun u v => pairing u v
  have h1 := @fourier_clm (RealEuclideanCoordinates 𝕜 (Fin n × Fin n)) _ _ _ _ _ (Mx n 𝕜) _ _ _ _ EuclideanToMatrixEquiv ConjTransposeIsometry
    (fun x y : Mx n 𝕜 => ek (of x * of y).trace) hp (muM μ n n) _
  obtain ⟨T, hT⟩ := h1 hg
  have hT' : ∀ (Φ : 𝓢(Mx n 𝕜, ℂ)) y, MatrixFourierTransform₂ μ Φ y = T Φ y := fun Φ y => (hT Φ y).symm
  have t1 := Th_tendsto Ψ
  have t2 : Tendsto (fun m => T (SchwartzCutoff Ψ m)) atTop (𝓝 (T Ψ)) := (T.continuous.tendsto Ψ).comp t1
  refine ⟨SchwartzCutoff Ψ, Th_cs Ψ, fun P ε hε => ?_⟩
  obtain ⟨m1, b1⟩ := bd_of_tendsto t1 P ε hε
  obtain ⟨m2, b2⟩ := bd_of_tendsto t2 P ε hε
  refine ⟨max m1 m2, fun m hm x => ⟨b1 m (le_of_max_le_left hm) x, ?_⟩⟩
  rw [hT', hT']
  exact b2 m (le_of_max_le_right hm) x

end GeneralLinearForms.Proofs₂.MatrixFourierSchwartzContinuity
