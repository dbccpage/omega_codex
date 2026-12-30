import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.TateIntegrals.IntegrableMajorant

open Filter Complex MeasureTheory Set
open scoped ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.TateConditionalConvergence
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.JacquetIntertwiningConstant

variable {𝕜 : Type} [RCLike 𝕜]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

lemma modulus_rpow_div_norm (σ : ℝ) {τ : 𝕜} (h : τ ≠ 0) : md τ ^ (σ - 1) / ‖τ‖ = md τ ^ (σ - 1 - 1 / dd 𝕜) := by
  rw [Real.rpow_sub (modulus_unit_pos h) (σ - 1), one_div]
  congr 1
  unfold md
  rw [Real.pow_rpow_inv_natCast (norm_nonneg _) (dpos (𝕜 := 𝕜)).ne']

lemma modulus_le_pow_iff_norm_le {τ : 𝕜} {ρ : ℝ} (hρ : 0 ≤ ρ) : md τ ≤ ρ ^ dd 𝕜 ↔ ‖τ‖ ≤ ρ :=
  pow_le_pow_iff_left₀ (norm_nonneg _) hρ (dpos (𝕜 := 𝕜)).ne'

lemma pb (x : CharacterEntry) (B : 𝕜 → ℂ) {R M ρ : ℝ} (hR : ∀ u, B u ≠ 0 → ‖u‖ ≤ R) (hM : ∀ u, ‖B u‖ ≤ M) (hR0 : 0 ≤ R) (τ t : 𝕜) (hτ : ‖τ‖ ≤ ρ) :
    ‖B (t + τ) * Kf x t‖ ≤ M * (if md t ≤ (R + ρ) ^ dd 𝕜 then 1 * md t ^ (x.2.re - 1) else 0 * md t ^ (-2 : ℝ)) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hr : 0 ≤ M * (if md t ≤ (R + ρ) ^ dd 𝕜 then 1 * md t ^ (x.2.re - 1) else 0 * md t ^ (-2 : ℝ)) := by
    refine mul_nonneg hM0 ?_
    split_ifs
    · rw [one_mul]; exact Real.rpow_nonneg (pow_nonneg (norm_nonneg _) _) _
    · simp
  by_cases ht : t = 0
  · subst ht; simpa [Kf_zero] using hr
  by_cases hb : B (t + τ) = 0
  · simpa [hb] using hr
  have h1 : ‖t‖ ≤ R + ρ := by
    have := norm_sub_le (t + τ) τ
    rw [add_sub_cancel_right] at this
    linarith [hR _ hb]
  rw [if_pos ((modulus_le_pow_iff_norm_le (hR0.trans (by linarith [norm_nonneg τ]))).2 h1), norm_mul, Kf_norm x ht, one_mul]
  exact mul_le_mul_of_nonneg_right (hM _) (Real.rpow_nonneg (modulus_unit_pos ht).le _)

lemma pm (x : CharacterEntry) (B : 𝕜 → ℂ) (hB : Continuous B) : Measurable (fun p : 𝕜 × 𝕜 => B (p.2 + p.1) * Kf x p.2) :=
  (hB.measurable.comp (measurable_snd.add measurable_fst)).mul ((Kf_meas x).comp measurable_snd)

theorem G_int (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (x : CharacterEntry) (h0 : 0 < x.2.re) (h1 : x.2.re < 1 / dd 𝕜) (B : 𝕜 → ℂ) (hB : IsSmoothCompactlySupported B)
    (hI : ∫ u, B u ∂μ = 0) :
    (∀ τ, Integrable (fun t => B (t + τ) * Kf x t) μ) ∧ Integrable (fun τ => ∫ t, B (t + τ) * Kf x t ∂μ) μ := by
  obtain ⟨L, hL, ε, hε, hl⟩ := lip (𝕜 := 𝕜) x
  obtain ⟨R, hR0, hR'⟩ := hB.2.isCompact.isBounded.subset_closedBall_lt 0 0
  have hR : ∀ u, B u ≠ 0 → ‖u‖ ≤ R := fun u hu => by
    simpa using hR' (subset_tsupport _ (Function.mem_support.2 hu))
  obtain ⟨M, hM⟩ := hB.1.continuous.bounded_above_of_compact_support hB.2
  have hloc : ∀ ρ : ℝ, 0 ≤ ρ → Integrable (fun t : 𝕜 => M * (if md t ≤ (R + ρ) ^ dd 𝕜 then 1 * md t ^ (x.2.re - 1) else 0 * md t ^ (-2 : ℝ))) μ :=
    fun ρ hρ => (maj μ _ _ _ 1 0 (pow_pos (by linarith) _) (by linarith) (by norm_num)).const_mul M
  have hint : ∀ τ, Integrable (fun t => B (t + τ) * Kf x t) μ := fun τ =>
    (hloc ‖τ‖ (norm_nonneg _)).mono' ((pm x B hB.1.continuous).comp (measurable_const.prodMk measurable_id) : Measurable fun t => B (t + τ) * Kf x t).aestronglyMeasurable
      (Eventually.of_forall fun t => pb x B hR hM hR0.le τ t le_rfl)
  refine ⟨hint, ?_⟩
  have hBi := integrable_of_bump hB μ
  set ρ := R / ε with hρ
  have hρ0 : 0 < ρ := div_pos hR0 hε
  set C1 := ∫ t : 𝕜, M * (if md t ≤ (R + ρ) ^ dd 𝕜 then 1 * md t ^ (x.2.re - 1) else 0 * md t ^ (-2 : ℝ)) ∂μ with hC1
  set C2 := (∫ u, ‖B u‖ ∂μ) * (L * R) with hC2
  refine (maj μ (ρ ^ dd 𝕜) 0 (x.2.re - 1 - 1 / dd 𝕜) C1 C2 (pow_pos hρ0 _) (by norm_num) (by linarith)).mono'
    ((pm x B hB.1.continuous).stronglyMeasurable.integral_prod_right (ν := μ)).aestronglyMeasurable (Eventually.of_forall fun τ => ?_)
  split_ifs with hc
  · rw [Real.rpow_zero, mul_one]
    exact norm_integral_le_of_norm_le (hloc ρ hρ0.le) (Eventually.of_forall fun t => pb x B hR hM hR0.le τ t ((modulus_le_pow_iff_norm_le hρ0.le).1 hc))
  · have hτρ : ρ < ‖τ‖ := not_le.1 fun h => hc ((modulus_le_pow_iff_norm_le hρ0.le).2 h)
    have hτ : τ ≠ 0 := norm_pos_iff.1 (hρ0.trans hτρ)
    have hn : 0 < ‖τ‖ := norm_pos_iff.2 hτ
    have hRτ : R < ε * ‖τ‖ := by rw [hρ, div_lt_iff₀ hε] at hτρ; linarith
    have e1 : ∫ t, B (t + τ) * Kf x t ∂μ = ∫ u, B u * Kf x (u - τ) ∂μ := by
      rw [← integral_add_right_eq_self (fun u => B u * Kf x (u - τ)) τ]
      simp
    have i1 : Integrable (fun u => B u * Kf x (u - τ)) μ := by
      have := (hint τ).comp_sub_right τ
      simpa using this
    have e2 : ∫ u, B u * Kf x (u - τ) ∂μ = ∫ u, B u * (Kf x (u - τ) - Kf x (-τ)) ∂μ := by
      simp_rw [mul_sub]
      rw [integral_sub i1 (hBi.mul_const _), integral_mul_const, hI, zero_mul, sub_zero]
    rw [e1, e2]
    have e3 : C2 * md τ ^ (x.2.re - 1 - 1 / dd 𝕜) = ∫ u, ‖B u‖ * (L * R / ‖τ‖ * ‖Kf x τ‖) ∂μ := by
      rw [integral_mul_const, hC2, ← modulus_rpow_div_norm _ hτ, Kf_norm x hτ]; ring
    rw [e3]
    refine norm_integral_le_of_norm_le (hBi.norm.mul_const _) (Eventually.of_forall fun u => ?_)
    rw [norm_mul]
    by_cases hb : B u = 0
    · simp [hb]
    refine mul_le_mul_of_nonneg_left ((large x hl hτ ((hR u hb).trans_lt hRτ)).trans ?_) (norm_nonneg _)
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hR u hb) hL) hn.le

end GeneralLinearForms.Proofs₂.TateConditionalConvergence
