import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Uniqueness.TranslatedFamilyContinuity

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UniquenessOpenCellFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem additiveCharacter_add_eq_mul (a b : 𝕜) : ek (a + b) = ek a * ek b := by
  unfold ek; rw [← Complex.exp_add]; congr 1; rw [map_add]; push_cast; ring

theorem additiveCharacter_zero : ek (0 : 𝕜) = 1 := by unfold ek; simp

theorem s_add (x y : Fin n → 𝕜) : SymmetricFunctions.sup 0 (ur (x + y)) = SymmetricFunctions.sup 0 (ur x) + SymmetricFunctions.sup 0 (ur y) := by
  simp only [JacquetIntegralRowDerivative.superdiagonal_rowUnipotent, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

theorem s_neg (x : Fin n → 𝕜) : SymmetricFunctions.sup 0 (ur (-x)) = -SymmetricFunctions.sup 0 (ur x) := by
  have := s_add x (-x)
  rw [add_neg_cancel, unipotentRow_zero₂] at this
  have h1 : SymmetricFunctions.sup 0 (1 : GL (Fin (n + 1)) 𝕜) = 0 := by
    rw [← unipotentRow_zero₂ (𝕜 := 𝕜) (n := n), JacquetIntegralRowDerivative.superdiagonal_rowUnipotent]; simp
  rw [h1] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem bump_comp_neg {β : (Fin n → 𝕜) → ℂ} (h : IsSmoothCompactlySupported β) : IsSmoothCompactlySupported fun x => β (-x) :=
  ⟨h.1.comp contDiff_neg, h.2.comp_homeomorph (Homeomorph.neg _)⟩

theorem contDiff_additiveCharacter_unipotentRow (c : 𝕜) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : Fin n → 𝕜 => ek (c * SymmetricFunctions.sup 0 (ur x)) := by
  simp only [JacquetIntegralRowDerivative.superdiagonal_rowUnipotent]
  unfold ek
  refine Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (RCLike.reCLM.contDiff.comp (contDiff_const.mul (ContDiff.sum fun b _ => ?_)))))
  split_ifs
  · exact contDiff_apply ℝ 𝕜 b
  · exact contDiff_const

def b0 (c : 𝕜) (b : (Fin n → 𝕜) → ℂ) : (Fin n → 𝕜) → ℂ := fun x => b (-x) * ek (c * SymmetricFunctions.sup 0 (ur x))

theorem bump_twist (c : 𝕜) {b : (Fin n → 𝕜) → ℂ} (h : IsSmoothCompactlySupported b) : IsSmoothCompactlySupported (b0 c b) :=
  ⟨(bump_comp_neg h).1.mul (contDiff_additiveCharacter_unipotentRow c), (bump_comp_neg h).2.mul_right⟩

theorem swap (k1b : LieDerivativeRules) (k1d : InducedSpaceStability) (k3 : SmoothNormPolynomialGrowth) (k4 : SmoothNormTranslationLipschitz) (cvl : FunctionalCommutesWithIntegral) [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (c : 𝕜) {L : List CharacterEntry}
    (l : (GL (Fin (n + 1)) 𝕜 → ℂ) →ₗ[ℂ] ℂ) (N : ℕ) (C₀ : ℝ) (hl : ∀ f ∈ NormalisedPrincipalSeries L, ∀ B, PBk N f B → ‖l f‖ ≤ C₀ * B) (hT : IsWhittakerFunctionalOn c (NormalisedPrincipalSeries L) l)
    (G : (Fin n → 𝕜) → GL (Fin (n + 1)) 𝕜 → ℂ) (hG : ∀ y, G y ∈ NormalisedPrincipalSeries L) (hc : ∀ y₀ (ε : ℝ), 0 < ε → ∀ᶠ y in 𝓝 y₀, PBk N (G y - G y₀) ε)
    (κ : (Fin n → 𝕜) → Fin n → 𝕜) (hκ : Continuous κ) (bb : (Fin n → 𝕜) → ℝ) (hbI : Integrable bb (Measure.pi fun _ => μ))
    (hb : ∀ y, PBk N (fun x => G y (x * ur (κ y))) (bb y)) (H : GL (Fin (n + 1)) 𝕜 → ℂ) (hH : H ∈ NormalisedPrincipalSeries L) (hHe : ∀ g, H g = ∫ y, G y (g * ur (κ y)) ∂Measure.pi fun _ => μ) :
    l H = ∫ y, ek (c * SymmetricFunctions.sup 0 (ur (κ y))) * l (G y) ∂Measure.pi fun _ => μ := by
  have := (cvl 𝕜 (n + 1) (Fin n → 𝕜) (Measure.pi fun _ => μ) L N C₀ l (fun y x => G y (x * ur (κ y))) bb hl (fun y => translate_right_mem_inducedSpace k1d (hG y) _) hbI hb
    (continuous_translate_family_derivNorm k1b k1d k3 k4 N G hG hc κ hκ) H hH hHe).2
  rw [this]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  exact hT (G y) (hG y) (ur (κ y)) (uni_ur _)

theorem functional_convolution_eq_self (k1b : LieDerivativeRules) (k1d : InducedSpaceStability) (k3 : SmoothNormPolynomialGrowth) (k4 : SmoothNormTranslationLipschitz) (cvl : FunctionalCommutesWithIntegral) [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (c : 𝕜) {L : List CharacterEntry}
    (l : (GL (Fin (n + 1)) 𝕜 → ℂ) →ₗ[ℂ] ℂ) (N : ℕ) (C₀ : ℝ) (hl : ∀ f ∈ NormalisedPrincipalSeries L, ∀ B, PBk N f B → ‖l f‖ ≤ C₀ * B) (hT : IsWhittakerFunctionalOn c (NormalisedPrincipalSeries L) l)
    {b : (Fin n → 𝕜) → ℂ} (hb : IsSmoothCompactlySupported b) (h1 : ∫ x, b x ∂(Measure.pi fun _ => μ) = 1) {F : GL (Fin (n + 1)) 𝕜 → ℂ} (hF : F ∈ NormalisedPrincipalSeries L) :
    l (cv μ F fun z => b0 c b (-z)) = l F := by
  set B : (Fin n → 𝕜) → ℂ := fun z => b0 c b (-z) with hBd
  have hB : IsSmoothCompactlySupported B := bump_comp_neg (bump_twist c hb)
  obtain ⟨A, r, h3⟩ := k3 𝕜 (n + 1) L 0 N
  obtain ⟨BF, hBF⟩ := (h3 L (nr_self _ L) F hF).1
  have e := swap k1b k1d k3 k4 cvl μ c l N C₀ hl hT (fun y => B y • F) (fun y => smul_mem_inducedSpace k1d hF _) ?_ id continuous_id
    (fun y => A * (1 + ‖y‖) ^ r * (‖B y‖ * BF)) ?_ ?_ (cv μ F B) (convolution_mem_inducedSpace μ hF hB) ?_
  · rw [e]
    have : ∀ y, ek (c * SymmetricFunctions.sup 0 (ur (id y))) * l (B y • F) = b y * l F := by
      intro y
      rw [map_smul, smul_eq_mul, hBd]
      simp only [b0, id, neg_neg, s_neg]
      have : ek (c * SymmetricFunctions.sup 0 (ur y)) * ek (c * -SymmetricFunctions.sup 0 (ur y)) = 1 := by rw [← additiveCharacter_add_eq_mul, mul_neg, add_neg_cancel, additiveCharacter_zero]
      linear_combination (b y * l F) * this
    simp only [this]
    rw [integral_mul_const, h1, one_mul]
  · intro y₀ ε e0
    have t : Tendsto (fun y => ‖B y - B y₀‖ * BF) (𝓝 y₀) (𝓝 0) := by
      have : Continuous fun y => ‖B y - B y₀‖ * BF := ((hB.1.continuous.sub continuous_const).norm).mul continuous_const
      simpa using this.tendsto y₀
    filter_upwards [t.eventually (gt_mem_nhds e0)] with y hy
    have := derivBound_mono_bound (derivBound_smul hBF (B y - B y₀)) hy.le
    rwa [sub_smul] at this
  · refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · have := hB.1.continuous
      fun_prop
    · exact (hB.2.norm.mul_right (f' := fun _ => BF)).mul_left (f := fun y => A * (1 + ‖y‖) ^ r)
  · intro y
    exact (h3 L (nr_self _ L) _ (smul_mem_inducedSpace k1d hF _)).2 _ (ur y) (1 + ‖y‖) (by linarith [norm_nonneg y]) (Bn_one_add_norm_ur _) (derivBound_smul hBF _)
  · intro g
    simp only [cv, id, Pi.smul_apply, smul_eq_mul, mul_comm]

end GeneralLinearForms.Proofs₂.UniquenessOpenCellFormula
