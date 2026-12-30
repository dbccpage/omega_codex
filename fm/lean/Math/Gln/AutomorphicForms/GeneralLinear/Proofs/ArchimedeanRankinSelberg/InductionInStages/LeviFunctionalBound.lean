import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.InductionInStages.TwoStepBound

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.LeviFunctionalBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Proofs₂.JacquetIntegralConvergence GeneralLinearForms.Proofs₂.SmoothFunctionsOfMatrixEntries

variable {n₁ n₂ : ℕ}

theorem cont (k1d : InducedSpaceStability) (k2 : St_k2) (k3 : SmoothNormPolynomialGrowth) (k4 : SmoothNormTranslationLipschitz) (μ : Measure ℝ) (L₁ L₂ : List CharacterEntry) (E : ℕ → ℝ) (K : ℕ) (C : ℝ)
    (hbd : ∀ f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) (L₁ ++ L₂), ∀ B, PBk K f B → ∀ (y : GL (Fin (n₁ + n₂)) ℝ) (t : Fin (n₁ + n₂) → ℝˣ) (o : GL (Fin (n₁ + n₂)) ℝ),
      Uni y → IsUnitaryGL o → ‖BlockJacquetFunctional μ L₁ L₂ f (y * dg t * o)‖ ≤ C * B * pw (n₁ + n₂) E t)
    {f : GL (Fin (n₁ + n₂)) ℝ → ℂ} (hf : f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) (L₁ ++ L₂)) : Continuous (BlockJacquetFunctional μ L₁ L₂ f) := by
  obtain ⟨A, δ, hδ, h4⟩ := k4 ℝ (n₁ + n₂) (L₁ ++ L₂) 0 K
  obtain ⟨A₃, r₃, h3⟩ := k3 ℝ (n₁ + n₂) (L₁ ++ L₂) 0 (K + 1)
  have nr : IsNearExponentList (n₁ + n₂) (L₁ ++ L₂) 0 (L₁ ++ L₂) := fun i _ => by simp
  obtain ⟨B₁, hB₁⟩ := (h3 _ nr f hf).1
  rw [continuous_iff_continuousAt]
  intro g₀
  obtain ⟨y, t, o, hy, ho, hg⟩ := exists_iwasawa_decomposition_real k2 g₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  set κ : ℝ := |C * (A * B₁) * pw (n₁ + n₂) E t| + 1 with hκ
  have hκ0 : 0 < κ := by positivity
  set η : ℝ := min δ (ε / (2 * κ)) with hη
  have hη0 : 0 < η := lt_min hδ (by positivity)
  have ev : ∀ᶠ g in 𝓝 g₀, ∀ a b, ‖((g₀⁻¹ * g).val - 1) a b‖ ≤ η := by
    rw [Filter.eventually_all]; intro a
    rw [Filter.eventually_all]; intro b
    have hc : Continuous fun g : GL (Fin (n₁ + n₂)) ℝ => ‖((g₀⁻¹ * g).val - 1) a b‖ := by
      have h1 : Continuous fun g : GL (Fin (n₁ + n₂)) ℝ => (g₀⁻¹ * g).val := Units.continuous_val.comp (continuous_const.mul continuous_id)
      exact ((h1.matrix_elem a b).sub continuous_const).norm
    refine (hc.tendsto g₀).eventually_le_const ?_
    simpa using hη0
  filter_upwards [ev] with g hg'
  have hR : (fun x => f (x * (g₀⁻¹ * g))) ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) (L₁ ++ L₂) := (k1d ℝ _ _ f f hf hf).2.2.2.2 _
  have hΔ := (k1d ℝ _ _ f _ hf hR).1 (-1)
  have hP := h4 _ nr f hf B₁ (g₀⁻¹ * g) η hη0.le (min_le_left _ _) hg' hB₁
  rw [show (fun x => f (x * (g₀⁻¹ * g)) - f x) = (-1 : ℂ) • f + fun x => f (x * (g₀⁻¹ * g)) by
    funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring] at hP
  have hb := hbd _ hΔ _ hP y t o hy ho
  rw [← hg, LQ_linear, ← LQ_mul_right, mul_inv_cancel_left] at hb
  rw [dist_eq_norm, show BlockJacquetFunctional μ L₁ L₂ f g - BlockJacquetFunctional μ L₁ L₂ f g₀ = -1 * BlockJacquetFunctional μ L₁ L₂ f g₀ + BlockJacquetFunctional μ L₁ L₂ f g by ring]
  calc _ ≤ C * (A * η * B₁) * pw (n₁ + n₂) E t := hb
    _ = η * (C * (A * B₁) * pw (n₁ + n₂) E t) := by ring
    _ ≤ η * κ := mul_le_mul_of_nonneg_left (by rw [hκ]; linarith [le_abs_self (C * (A * B₁) * pw (n₁ + n₂) E t)]) hη0.le
    _ ≤ ε / (2 * κ) * κ := mul_le_mul_of_nonneg_right (min_le_right _ _) hκ0.le
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

theorem main : ArchimedeanWhittaker.St_lam → JacquetFunctionals.LieDerivativeRules → JacquetFunctionals.ChainRuleAlongCurve → JacquetFunctionals.InducedSpaceStability → JacquetFunctionals.St_k2 → JacquetFunctionals.SmoothNormPolynomialGrowth → JacquetFunctionals.SmoothNormTranslationLipschitz → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → St_rs2 → ConcatenatedPartialIntegralSmooth → ConcatenationTorusBound := by
  intro _ k1b _ k1d k2 k3 k4 _ rs hp μ hμ n₁ n₂ L₁ L₂ h₁ h₂ e₁ e₂ T₁ T₂
  obtain ⟨K, C, h⟩ := bd k1b k1d k2 k3 rs hp μ hμ L₁ L₂ h₁ h₂ e₁ e₂ T₁ T₂
  exact ⟨K, C, fun f hf B hB => ⟨cont k1d k2 k3 k4 μ L₁ L₂ _ K C h hf, fun y t o hy ho => h f hf B hB y t o hy ho⟩⟩

end GeneralLinearForms.Proofs₂.LeviFunctionalBound
