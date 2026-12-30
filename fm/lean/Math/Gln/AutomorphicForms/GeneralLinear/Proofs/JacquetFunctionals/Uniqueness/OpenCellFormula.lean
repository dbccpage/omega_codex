import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Uniqueness.ConvolutionPointwise

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UniquenessOpenCellFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem appB (k1b : LieDerivativeRules) (k1d : InducedSpaceStability) (k3 : SmoothNormPolynomialGrowth) (k4 : SmoothNormTranslationLipschitz) (rs : St_res) (resb : RestrictionDecayBound) (cell : St_cell) (celb : CellSectionNormBound) (cvl : FunctionalCommutesWithIntegral) (nxi : JapaneseBracketWeightIntegrable)
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (c : 𝕜) {L : List CharacterEntry}
    (l : (GL (Fin (n + 1)) 𝕜 → ℂ) →ₗ[ℂ] ℂ) (N : ℕ) (C₀ : ℝ) (hl : ∀ f ∈ NormalisedPrincipalSeries L, ∀ B, PBk N f B → ‖l f‖ ≤ C₀ * B) (hT : IsWhittakerFunctionalOn c (NormalisedPrincipalSeries L) l) (A : ℝ) (r : ℕ)
    (h3 : ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n + 1) L, ∀ (B : ℝ) (g : GL (Fin (n + 1)) 𝕜) (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C g → PBk N f B → PBk N (fun x => f (x * g)) (A * C ^ r * B))
    {β : (Fin n → 𝕜) → ℂ} (hβ : IsSmoothCompactlySupported β) {F : GL (Fin (n + 1)) 𝕜 → ℂ} (hF : F ∈ NormalisedPrincipalSeries L) (hv : ∀ g, vv 0 g = 0 → F g = 0)
    (C : ℝ) (hC : ∀ y, PBk N (JacquetFunctionals.res F y) (C * nx y ^ (-(DegreeMulRankAddOne 𝕜 n + r)))) :
    l (cv μ F fun z => β (-z)) = ∫ y, ek (c * SymmetricFunctions.sup 0 (ur (-y))) * l (TT L (JacquetFunctionals.res F y) β) ∂Measure.pi fun _ => μ := by
  obtain ⟨C₁, hC₁⟩ := celb 𝕜 n L 0 N β hβ
  obtain ⟨C₂, r₂, hC₂⟩ := resb 𝕜 n L 0 N
  have hr : ∀ y, JacquetFunctionals.res F y ∈ NormalisedPrincipalSeries L := fun y => (rs 𝕜 n L y).1 F hF
  refine swap k1b k1d k3 k4 cvl μ c l N C₀ hl hT (fun y => TT L (JacquetFunctionals.res F y) β) (fun y => (cell 𝕜 n L _ (hr y) β hβ).1) ?_ (fun y => -y) continuous_neg
    (fun y => |A| * 2 ^ r * |C₁ * C| * (nx y ^ (-DegreeMulRankAddOne 𝕜 n) * (1 + ‖y‖))) ((nxi 𝕜 μ n inferInstance).const_mul _) ?_ _ (convolution_mem_inducedSpace μ hF (bump_comp_neg hβ)) (convolution_apply_eq_integral cell rs μ hF hv hβ)
  · intro y₀ ε e0
    filter_upwards [trc k1d k3 k4 hF N y₀ (show 0 < ε / (|C₁ * C₂| + 1) by positivity)] with y hy
    have hD : (fun x => F (x * ur y) - F (x * ur y₀)) ∈ NormalisedPrincipalSeries L := inducedSpace_sub_mem k1d (translate_right_mem_inducedSpace k1d hF (ur y)) (translate_right_mem_inducedSpace k1d hF (ur y₀))
    have e : JacquetFunctionals.res F y - JacquetFunctionals.res F y₀ = JacquetFunctionals.res (fun x => F (x * ur y) - F (x * ur y₀)) 0 := by
      funext h
      simp only [Pi.sub_apply, JacquetFunctionals.res, unipotentRow_zero₂, mul_one]
      ring
    have a1 := hC₂ L (nr_self _ L) _ hD _ hy 0
    have a2 := hC₁ L (nr_self _ L) _ ((rs 𝕜 n L 0).1 _ hD) _ a1
    rw [TT_sub, e]
    refine derivBound_mono_bound a2 ?_
    have n0 : nx (0 : Fin n → 𝕜) = 1 := by simp [nx]
    rw [n0, Real.one_rpow, mul_one, ← mul_assoc]
    calc C₁ * C₂ * (ε / (|C₁ * C₂| + 1)) ≤ (|C₁ * C₂| + 1) * (ε / (|C₁ * C₂| + 1)) :=
          mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by linarith)) (by positivity)
      _ = ε := by field_simp
  · intro y
    have a1 := hC₁ L (nr_self _ L) _ (hr y) _ (hC y)
    have a2 := h3 _ (cell 𝕜 n L _ (hr y) β hβ).1 _ (ur (-y)) (1 + ‖-y‖) (by linarith [norm_nonneg (-y)]) (Bn_one_add_norm_ur _) a1
    rw [norm_neg] at a2
    exact derivBound_mono_bound a2 (polynomial_mul_decay_le A C₁ C (DegreeMulRankAddOne 𝕜 n) (nx y) ‖y‖ r (one_le_normWeight₂ y) (norm_nonneg y) (norm_le_normWeight y))

theorem main : LieDerivativeRules → InducedSpaceStability → SmoothNormPolynomialGrowth → SmoothNormTranslationLipschitz → St_res → RestrictionDecayBound → St_cell → CellSectionNormBound → FunctionalCommutesWithIntegral → JapaneseBracketWeightIntegrable → St_u3 := by
  intro k1b k1d k3 k4 rs resb cell celb cvl nxi 𝕜 _ _ _ μ n c L l b hμ hl hT hb h1
  haveI := hμ.1
  obtain ⟨N, C₀, hl⟩ := hl
  obtain ⟨A, r, h3⟩ := k3 𝕜 (n + 1) L 0 N
  refine ⟨N, DegreeMulRankAddOne 𝕜 n + r, fun F hF hv hC => ?_⟩
  obtain ⟨C, hC⟩ := hC
  rw [← functional_convolution_eq_self k1b k1d k3 k4 cvl μ c l N C₀ hl hT hb h1 hF,
    appB k1b k1d k3 k4 rs resb cell celb cvl nxi μ c l N C₀ hl hT A r (fun f hf => (h3 L (nr_self _ L) f hf).2) (bump_twist c hb) hF hv C hC]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [s_neg, mul_neg]
  rw [mul_comm]
  rfl

end GeneralLinearForms.Proofs₂.UniquenessOpenCellFormula
