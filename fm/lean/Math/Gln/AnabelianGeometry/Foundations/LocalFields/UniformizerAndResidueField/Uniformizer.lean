import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.UniformizerAndResidueField.FinitelyManyNorms
noncomputable section
open Classical
namespace PadicSections.G.LocalFieldUniformizer
open PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalFieldCompactness

variable {l : ℕ} [hl : Fact l.Prime]

theorem padicComplex_norm_prime₁₅ : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := by
  have : (l : ℂ_[l]) = algebraMap ℚ_[l] ℂ_[l] (l : ℚ_[l]) := by simp
  rw [this]
  exact (PadicComplex.norm_extends' l (l : ℚ_[l])).trans Padic.norm_p

theorem unif (k : FinitePadicSubfield l) : ∃ ϖ : k.1, 0 < ‖(ϖ : ℂ_[l])‖ ∧ ‖(ϖ : ℂ_[l])‖ < 1 ∧
    (∀ a ∈ k.1, ‖a‖ < 1 → ‖a‖ ≤ ‖(ϖ : ℂ_[l])‖) ∧
    ∀ a ∈ k.1, a ≠ 0 → ∃ i : ℤ, ‖a‖ = ‖(ϖ : ℂ_[l])‖ ^ i := by
  have hl1 : (1 : ℝ) < l := by exact_mod_cast hl.out.one_lt
  have hli : (l : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl1
  have hlp : (0 : ℝ) < (l : ℝ)⁻¹ := by positivity
  set V := norm '' {y : ℂ_[l] | y ∈ k.1 ∧ (l : ℝ)⁻¹ ≤ ‖y‖ ∧ ‖y‖ ≤ 1} ∩ Set.Iio 1 with hV
  have hVf : V.Finite := (fin_vals k _ hlp).subset Set.inter_subset_left
  have hlk : (l : ℂ_[l]) ∈ k.1 := by
    have := k.1.natCast_mem l; exact this
  have hVn : V.Nonempty := ⟨_, ⟨(l : ℂ_[l]), ⟨hlk, padicComplex_norm_prime₁₅.ge, padicComplex_norm_prime₁₅.le.trans hli.le⟩, rfl⟩, by
    show ‖(l : ℂ_[l])‖ < 1; rw [padicComplex_norm_prime₁₅]; exact hli⟩
  obtain ⟨m, hmV, hmax⟩ := Set.exists_max_image V id hVf hVn
  obtain ⟨⟨y, ⟨hyk, hyl, hy1⟩, rfl⟩, hm1⟩ := hmV
  have hm1' : ‖y‖ < 1 := hm1
  have hle : ∀ a ∈ k.1, ‖a‖ < 1 → ‖a‖ ≤ ‖y‖ := by
    intro a ha ha1
    by_cases hal : (l : ℝ)⁻¹ ≤ ‖a‖
    · have haV : ‖a‖ ∈ V := ⟨⟨a, ⟨ha, hal, ha1.le⟩, rfl⟩, ha1⟩
      by_contra hc
      push Not at hc
      have := hmax _ haV
      simp only [id] at this
      linarith
    · push Not at hal; exact hal.le.trans hyl
  have hy0 : 0 < ‖y‖ := hlp.trans_le hyl
  refine ⟨⟨y, hyk⟩, hy0, hm1', hle, ?_⟩
  intro a ha ha0
  show ∃ i : ℤ, ‖a‖ = ‖y‖ ^ i
  have hyi : 1 < ‖y‖⁻¹ := one_lt_inv₀ hy0 |>.2 hm1'
  obtain ⟨j, hj1, hj2⟩ := exists_mem_Ico_zpow (norm_pos_iff.2 ha0) hyi
  have hy0' : y ≠ 0 := norm_pos_iff.1 hy0
  set b := a * y ^ j with hb
  have hbk : b ∈ k.1 := k.1.mul_mem ha (zpow_mem hyk j)
  have hnb : ‖b‖ = ‖a‖ * ‖y‖ ^ j := by rw [hb, norm_mul, norm_zpow]
  have hb1 : 1 ≤ ‖b‖ := by
    rw [hnb]
    calc (1 : ℝ) = ‖y‖ ^ (-j) * ‖y‖ ^ j := by rw [← zpow_add₀ hy0.ne']; simp
      _ ≤ ‖a‖ * ‖y‖ ^ j := by gcongr; rwa [zpow_neg, ← inv_zpow]
  have hb2 : ‖b‖ < ‖y‖⁻¹ := by
    rw [hnb]
    have h := mul_lt_mul_of_pos_right hj2 (zpow_pos hy0 j)
    calc ‖a‖ * ‖y‖ ^ j < ‖y‖⁻¹ ^ (j + 1) * ‖y‖ ^ j := h
      _ = ‖y‖⁻¹ := by rw [inv_zpow', ← zpow_add₀ hy0.ne']; simp
  have hb0 : b ≠ 0 := by intro h; rw [h, norm_zero] at hb1; linarith
  have hbeq : ‖b‖ = 1 := by
    by_contra hne
    have hgt : 1 < ‖b‖ := lt_of_le_of_ne hb1 (Ne.symm hne)
    have hbi : ‖b⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hgt
    have := hle _ (k.1.inv_mem hbk) hbi
    rw [norm_inv] at this
    have h3 : ‖y‖⁻¹ ≤ ‖b‖ := by
      have := inv_anti₀ (by positivity) this
      rwa [inv_inv] at this
    linarith
  refine ⟨-j, ?_⟩
  have : ‖a‖ * ‖y‖ ^ j = 1 := hnb ▸ hbeq
  rw [zpow_neg]
  field_simp
  linarith [this]
end PadicSections.G.LocalFieldUniformizer
