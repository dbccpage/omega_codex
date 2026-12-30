import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.FactorOffPlace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.MeanApproximation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem near (K : GL (Fin n) (EE k) → ℂ) (hK : Continuous K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ σ : GL (Fin n) (EE k), ‖σ.val - 1‖ ≤ ε → ‖K σ - K 1‖ ≤ δ := by
  have hU : {y : GL (Fin n) (EE k) | ‖K y - K 1‖ < δ} ∈ 𝓝 1 :=
    (isOpen_lt (hK.sub continuous_const).norm continuous_const).mem_nhds (by simpa using hδ)
  obtain ⟨t, ht, htU⟩ := mem_comap.1 ((Units.isOpenEmbedding_val.isInducing.nhds_eq_comap (1 : GL (Fin n) (EE k))).ge hU)
  rw [Units.val_one] at ht
  obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.1 ht
  refine ⟨r / 2, by positivity, fun σ hσ => ?_⟩
  have : σ ∈ {y : GL (Fin n) (EE k) | ‖K y - K 1‖ < δ} := htU (hr (by rw [Metric.mem_ball, dist_eq_norm]; linarith))
  exact le_of_lt this

theorem quot {a b : ℂ} (hb : b ≠ 0) (h : ‖a - b‖ ≤ ‖b‖ / 8) : ‖a / b - 1‖ ≤ 1 / 8 := by
  have : a / b - 1 = (a - b) / b := by field_simp
  rw [this, norm_div, div_le_iff₀ (norm_pos_iff.2 hb)]
  linarith

theorem mean (K : GL (Fin n) (EE k) → ℂ) (hK : Continuous K) {δ ε : ℝ} (hδ : 0 ≤ δ) (h : ∀ σ : GL (Fin n) (EE k), ‖σ.val - 1‖ ≤ ε → ‖K σ - K 1‖ ≤ δ)
    (ν : Measure (GL (Fin n) (EE k))) (β : GL (Fin n) (EE k) → ℝ) (hm : Measurable β) (h0 : ∀ x, 0 ≤ β x) (hs : ∀ x, β x ≠ 0 → ‖x.val - 1‖ ≤ ε)
    (h1 : ∫ x, β x ∂ν = 1) : ‖(∫ x, K x * β x ∂ν) - K 1‖ ≤ δ := by
  have hi : Integrable β ν := by
    by_contra hn
    rw [integral_undef hn] at h1; exact zero_ne_one h1
  have hb : ∀ x, ‖(K x - K 1) * β x‖ ≤ δ * β x := by
    intro x
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 x)]
    by_cases hx : β x = 0
    · simp [hx]
    · exact mul_le_mul_of_nonneg_right (h x (hs x hx)) (h0 x)
  have hi2 : Integrable (fun x => (K x - K 1) * β x) ν :=
    (hi.const_mul δ).mono' (((hK.measurable.sub measurable_const).mul (Complex.measurable_ofReal.comp hm)).aestronglyMeasurable) (Eventually.of_forall hb)
  have hi3 : Integrable (fun x => K 1 * (β x : ℂ)) ν := hi.ofReal.const_mul _
  have e : (∫ x, K x * β x ∂ν) - K 1 = ∫ x, (K x - K 1) * β x ∂ν := by
    have e1 : (fun x => K x * (β x : ℂ)) = fun x => (K x - K 1) * β x + K 1 * (β x : ℂ) := by funext x; ring
    have e2 : ∫ x, (β x : ℂ) ∂ν = ((∫ x, β x ∂ν : ℝ) : ℂ) := integral_ofReal
    rw [e1, integral_add hi2 hi3, integral_const_mul, e2, h1]; simp
  rw [e]
  refine (norm_integral_le_of_norm_le (hi.const_mul δ) (Eventually.of_forall hb)).trans ?_
  rw [integral_const_mul, h1, mul_one]

theorem main : ExistsRadiusNearIdentityValue := by
  intro k _ _ n m K K' hK hK' h1 h1'
  obtain ⟨ε, hε, H⟩ := near K hK (δ := ‖K 1‖ / 8) (by have := norm_pos_iff.2 h1; positivity)
  obtain ⟨ε', hε', H'⟩ := near K' hK' (δ := ‖K' 1‖ / 8) (by have := norm_pos_iff.2 h1'; positivity)
  refine ⟨min (min ε ε') (1 / 2), lt_min (lt_min hε hε') (by norm_num), min_le_right _ _, fun σ hσ => ?_, fun ν β hm h0 hs hi => ?_⟩
  · exact quot h1' (H' σ (hσ.trans ((min_le_left _ _).trans (min_le_right _ _))))
  · exact quot h1 (mean K hK (by positivity) H ν β hm h0 (fun x hx => (hs x hx).trans ((min_le_left _ _).trans (min_le_left _ _))) hi)

end GeneralLinearForms.Proofs₂.MeanApproximation
