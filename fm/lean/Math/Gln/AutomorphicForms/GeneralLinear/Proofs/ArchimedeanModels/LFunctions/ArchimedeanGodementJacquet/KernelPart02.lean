import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.MellinTransforms

open Complex

namespace GeneralLinearForms.Proofs₂.GodementJacquetGrowthSplitting
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem main : GeneralLinearForms.ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ModerateGrowthSplitting := by
  intro chh 𝕜 _ χ M C hχ hb
  obtain ⟨hmd, hpos, hcont, _⟩ := chh 𝕜
  have hp : ∀ t : 𝕜ˣ, 0 < md t.val := fun t => hpos _ t.ne_zero
  have hinv : ∀ t : 𝕜ˣ, md (t⁻¹).val = (md t.val)⁻¹ := by
    intro t
    have h1 : md (t.val * (t⁻¹).val) = md t.val * md (t⁻¹).val := hmd _ _
    rw [Units.mul_inv] at h1
    have h2 : md (1 : 𝕜) = 1 := by simp [md]
    rw [h2] at h1
    exact eq_inv_of_mul_eq_one_right h1.symm
  let h : 𝕜ˣ → ℝ := fun a => min 1 (max 0 (-Real.log (md a.val)))
  have hh : Continuous h := by
    have h1 : Continuous fun a : 𝕜ˣ => md a.val := hcont.comp Units.continuous_val
    have h2 : Continuous fun a : 𝕜ˣ => Real.log (md a.val) := h1.log fun a => (hp a).ne'
    exact continuous_const.min (continuous_const.max h2.neg)
  have h0 : ∀ a, 0 ≤ h a := fun a => le_min zero_le_one (le_max_left _ _)
  have h1 : ∀ a, h a ≤ 1 := fun a => min_le_left _ _
  have hC : 0 ≤ C := by
    have := hb 1
    have h2 : 0 < (md (1 : 𝕜ˣ).val + (md (1 : 𝕜ˣ).val)⁻¹) ^ M := by have := hp 1; positivity
    by_contra hc
    push_neg at hc
    have : ‖χ 1‖ < 0 := lt_of_le_of_lt this (mul_neg_of_neg_of_pos hc h2)
    exact absurd (norm_nonneg _) (not_le.2 this)
  refine ⟨fun a => χ a * (h a : ℂ), fun a => χ a * ((1 - h a : ℝ) : ℂ), ⟨?_, ⟨M, C, fun t => ?_⟩, fun σ => ⟨0, fun t ht => ?_⟩⟩, ⟨?_, ⟨M, C, fun t => ?_⟩, fun σ => ?_⟩, fun a => ?_⟩
  · exact hχ.mul (continuous_ofReal.comp hh)
  · rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 t)]
    calc ‖χ t‖ * h t ≤ ‖χ t‖ * 1 := mul_le_mul_of_nonneg_left (h1 t) (norm_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact hb t
  · have : h t = 0 := by
      have hl : 0 ≤ Real.log (md t.val) := Real.log_nonneg ht
      show min 1 (max 0 (-Real.log (md t.val))) = 0
      rw [max_eq_left (by linarith), min_eq_right zero_le_one]
    simp [this]
  · exact (hχ.comp continuous_inv).mul (continuous_ofReal.comp (continuous_const.sub (hh.comp continuous_inv)))
  · show ‖χ t⁻¹ * ((1 - h t⁻¹ : ℝ) : ℂ)‖ ≤ _
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [h1 t⁻¹])]
    have h3 := hb t⁻¹
    rw [hinv, inv_inv, add_comm] at h3
    calc ‖χ t⁻¹‖ * (1 - h t⁻¹) ≤ ‖χ t⁻¹‖ * 1 := mul_le_mul_of_nonneg_left (by linarith [h0 t⁻¹]) (norm_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact h3
  · refine ⟨C * (Real.exp 1 + 1) ^ M * Real.exp |σ|, fun t ht => ?_⟩
    have hl : 0 ≤ Real.log (md t.val) := Real.log_nonneg ht
    have hlog : -Real.log (md (t⁻¹).val) = Real.log (md t.val) := by rw [hinv, Real.log_inv, neg_neg]
    by_cases norms_le_uniformBound : 1 ≤ Real.log (md t.val)
    · have : h t⁻¹ = 1 := by
        show min 1 (max 0 (-Real.log (md (t⁻¹).val))) = 1
        rw [hlog, max_eq_right hl, min_eq_left norms_le_uniformBound]
      have hz : χ t⁻¹ * ((1 - h t⁻¹ : ℝ) : ℂ) = 0 := by simp [this]
      show ‖χ t⁻¹ * ((1 - h t⁻¹ : ℝ) : ℂ)‖ ≤ _
      rw [hz, norm_zero]
      have := hp t
      positivity
    · push_neg at norms_le_uniformBound
      have hle : md t.val ≤ Real.exp 1 := by
        rw [← Real.exp_log (hp t)]; exact Real.exp_le_exp.2 norms_le_uniformBound.le
      show ‖χ t⁻¹ * ((1 - h t⁻¹ : ℝ) : ℂ)‖ ≤ _
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [h1 t⁻¹])]
      have h3 := hb t⁻¹
      rw [hinv, inv_inv, add_comm] at h3
      have h4 : (md t.val + (md t.val)⁻¹) ^ M ≤ (Real.exp 1 + 1) ^ M := by
        have : (md t.val)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
        have := hp t
        gcongr
      have h5 : Real.exp (-|σ|) ≤ md t.val ^ (-σ) := by
        rw [Real.rpow_def_of_pos (hp t)]
        apply Real.exp_le_exp.2
        have : |σ * Real.log (md t.val)| ≤ |σ| * 1 := by
          rw [abs_mul, abs_of_nonneg hl]; exact mul_le_mul_of_nonneg_left norms_le_uniformBound.le (abs_nonneg _)
        have h6 := neg_abs_le (σ * Real.log (md t.val))
        have h7 := le_abs_self (σ * Real.log (md t.val))
        nlinarith
      have h8 : 1 ≤ Real.exp |σ| * md t.val ^ (-σ) := by
        calc (1 : ℝ) = Real.exp |σ| * Real.exp (-|σ|) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          _ ≤ _ := mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
      calc ‖χ t⁻¹‖ * (1 - h t⁻¹) ≤ ‖χ t⁻¹‖ * 1 := mul_le_mul_of_nonneg_left (by linarith [h0 t⁻¹]) (norm_nonneg _)
        _ ≤ C * (Real.exp 1 + 1) ^ M := by rw [mul_one]; exact h3.trans (mul_le_mul_of_nonneg_left h4 hC)
        _ = C * (Real.exp 1 + 1) ^ M * 1 := (mul_one _).symm
        _ ≤ C * (Real.exp 1 + 1) ^ M * (Real.exp |σ| * md t.val ^ (-σ)) := mul_le_mul_of_nonneg_left h8 (by positivity)
        _ = _ := by ring
  · push_cast; ring

end GeneralLinearForms.Proofs₂.GodementJacquetGrowthSplitting
