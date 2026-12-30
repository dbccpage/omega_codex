import Gln.ArtinConjecture.GaloisFields.LFunctions.ConfigurationMean.TransformDecay
set_option autoImplicit false
open MeasureTheory Complex Filter Topology
noncomputable section
namespace ArtinGaloisProofs.NonemptyConfigurationTerms
open ArtinGalois.AW

theorem integrable_norm_kk_line_and_integral_le (hCut : ArtinGalois.LabelledConfigurationBounds.CutInt) : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ x : ℝ, 0 < x → x ≤ 1 →
    Integrable (fun α : ℝ => ‖kk ((x : ℂ) + α * I)‖) ∧ ∫ α : ℝ, ‖kk ((x : ℂ) + α * I)‖ ≤ K₀ / x := by
  obtain ⟨G, hGd, _, hGk, hGb⟩ := hCut.2
  obtain ⟨K, hK⟩ := hGb 2 1
  have hK0 : 0 ≤ K := by
    have := hK 0 (by simp); exact le_trans (norm_nonneg _) (by simpa using this)
  refine ⟨K * Real.pi, by positivity, fun x hx hx1 => ?_⟩
  have hre : ∀ α : ℝ, ((x : ℂ) + α * I).re = x := fun α => by simp
  have heq : ∀ α : ℝ, kk ((x : ℂ) + α * I) = G ((x : ℂ) + α * I) / ((x : ℂ) + α * I) := fun α =>
    hGk _ (by rw [hre]; exact hx)
  have hne : ∀ α : ℝ, (x : ℂ) + α * I ≠ 0 := fun α h => by
    have := congrArg Complex.re h; rw [hre] at this; simp at this; linarith
  have hpt : ∀ α : ℝ, ‖kk ((x : ℂ) + α * I)‖ ≤ (K / x) * (1 + α ^ 2)⁻¹ := by
    intro α
    rw [heq, norm_div]
    have hG := hK ((x : ℂ) + α * I) (by rw [hre, abs_of_pos hx]; exact hx1)
    have hn : x ≤ ‖(x : ℂ) + α * I‖ := by
      have := Complex.abs_re_le_norm ((x : ℂ) + α * I); rw [hre, abs_of_pos hx] at this; exact this
    have hn2 : |α| ≤ ‖(x : ℂ) + α * I‖ := by
      have := Complex.abs_im_le_norm ((x : ℂ) + α * I); simpa using this
    have h1 : (1 + ‖(x : ℂ) + α * I‖) ^ (-(2 : ℕ) : ℝ) ≤ (1 + α ^ 2)⁻¹ := by
      rw [Real.rpow_neg (by positivity), Nat.cast_ofNat, Real.rpow_two]
      apply inv_anti₀ (by positivity)
      nlinarith [abs_nonneg α, sq_abs α, norm_nonneg ((x : ℂ) + α * I)]
    rw [div_le_iff₀ (by linarith)]
    calc ‖G ((x : ℂ) + α * I)‖ ≤ K * (1 + α ^ 2)⁻¹ := hG.trans (by gcongr)
      _ = K / x * (1 + α ^ 2)⁻¹ * x := by field_simp
      _ ≤ K / x * (1 + α ^ 2)⁻¹ * ‖(x : ℂ) + α * I‖ := by gcongr
  have hcont : Continuous (fun α : ℝ => ‖kk ((x : ℂ) + α * I)‖) := by
    have : (fun α : ℝ => ‖kk ((x : ℂ) + α * I)‖) = fun α : ℝ => ‖G ((x : ℂ) + α * I) / ((x : ℂ) + α * I)‖ := by
      funext α; rw [heq]
    rw [this]
    exact ((hGd.continuous.comp (by fun_prop)).div (by fun_prop) hne).norm
  have hint : Integrable (fun α : ℝ => ‖kk ((x : ℂ) + α * I)‖) :=
    Integrable.mono' (integrable_inv_one_add_sq.const_mul (K / x)) hcont.aestronglyMeasurable
      (Eventually.of_forall fun α => by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hpt α)
  refine ⟨hint, ?_⟩
  calc ∫ α : ℝ, ‖kk ((x : ℂ) + α * I)‖ ≤ ∫ α : ℝ, K / x * (1 + α ^ 2)⁻¹ :=
        integral_mono hint (integrable_inv_one_add_sq.const_mul _) hpt
    _ = K * Real.pi / x := by rw [integral_const_mul, integral_univ_inv_one_add_sq]; ring

theorem outer_integral_bound (hCut : ArtinGalois.LabelledConfigurationBounds.CutInt) (C : ℝ) (hC : 0 ≤ C) : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ {B : Base} (W : TowerWithFamilies B)
    (i : W.Fam) (h : ℕ) (y' e₄ : ℝ) (u : ℂ), 1 ≤ W.X i → 0 < W.T i → 0 ≤ y' + W.ι i - u.re →
    0 < 3 * y' + W.ι i → 3 * y' + W.ι i ≤ 1 →
    Integrable (fun o : ℝ × ℝ => ‖OuterVariableFactor W i h y' e₄ u o‖ * (1 + |o.1|) ^ C) ∧
    ∫ o : ℝ × ℝ, ‖OuterVariableFactor W i h y' e₄ u o‖ * (1 + |o.1|) ^ C ≤
      K₀ * (‖((2 * Real.pi : ℂ) ^ (h + 2))⁻¹‖ * (W.T i ^ e₄) ^ (3 * y' + W.ι i) *
        ((1 + ArtinGalois.A9.lX W i / 20 + ((2 * ArtinGalois.HankelTransformContinuation.aa B + 3) * ArtinGalois.A9.lX W i + 1)) *
          Real.exp ((y' + W.ι i - u.re) * (1 + ArtinGalois.A9.lX W i / 20))) / (3 * y' + W.ι i)) := by
  obtain ⟨K₁, hK₁, hH⟩ := hat_line_int C hC
  obtain ⟨K₂, hK₂, hk⟩ := integrable_norm_kk_line_and_integral_le hCut
  refine ⟨K₁ * K₂, by positivity, fun {B} W i h y' e₄ u hX hT hx hxa hxa1 => ?_⟩
  have hl : 0 ≤ ArtinGalois.A9.lX W i := Real.log_nonneg hX
  obtain ⟨hi1, hb1⟩ := hH ((2 * ArtinGalois.HankelTransformContinuation.aa B + 3) * ArtinGalois.A9.lX W i + 1) (ArtinGalois.A9.lX W i / 20) (y' + W.ι i - u.re) hx
    (by positivity) (by have : (0 : ℝ) ≤ ArtinGalois.HankelTransformContinuation.aa B := Nat.cast_nonneg _; nlinarith)
  obtain ⟨hi2, hb2⟩ := hk (3 * y' + W.ι i) hxa hxa1
  set g₁ := fun υ : ℝ => ‖hat (ArtinGalois.A9.ηlo W i) (((y' + W.ι i - u.re : ℝ) : ℂ) + υ * I)‖ * (1 + |υ|) ^ C
  set g₂ := fun α : ℝ => ‖kk (((3 * y' + W.ι i : ℝ) : ℂ) + α * I)‖
  set R := W.T i ^ e₄ with hR
  have hRpos : 0 < R := Real.rpow_pos_of_pos hT _
  have hfun : (fun o : ℝ × ℝ => ‖OuterVariableFactor W i h y' e₄ u o‖ * (1 + |o.1|) ^ C) =
      fun o => (‖((2 * Real.pi : ℂ) ^ (h + 2))⁻¹‖ * R ^ (3 * y' + W.ι i)) * (g₁ o.1 * g₂ o.2) := by
    funext o
    simp only [OuterVariableFactor, g₁, g₂, norm_mul]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hRpos]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self, add_zero]
    ring
  have hg1 : g₁ = fun υ : ℝ => ‖hat (fun ν : ℝ => ((Real.smoothTransition (ν + ((2 * ArtinGalois.HankelTransformContinuation.aa B + 3) *
      ArtinGalois.A9.lX W i + 1)) * η₀ (ν - ArtinGalois.A9.lX W i / 20) : ℝ) : ℂ)) (((y' + W.ι i - u.re : ℝ) : ℂ) + υ * I)‖ *
      (1 + |υ|) ^ C := by
    simp only [g₁, ηlo_eq]
  have hint : Integrable (fun o : ℝ × ℝ => g₁ o.1 * g₂ o.2) := by
    rw [Measure.volume_eq_prod]; exact (hg1 ▸ hi1).mul_prod hi2
  rw [hfun]
  refine ⟨hint.const_mul _, ?_⟩
  rw [integral_const_mul]
  have hprod := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) g₁ g₂
  rw [Measure.volume_eq_prod, hprod]
  have e1 : ∫ υ, g₁ υ ≤ K₁ * ((1 + ArtinGalois.A9.lX W i / 20 + ((2 * ArtinGalois.HankelTransformContinuation.aa B + 3) * ArtinGalois.A9.lX W i + 1)) *
      Real.exp ((y' + W.ι i - u.re) * (1 + ArtinGalois.A9.lX W i / 20))) := by rw [hg1]; exact hb1
  have e2 : ∫ α, g₂ α ≤ K₂ / (3 * y' + W.ι i) := hb2
  have hg1n : 0 ≤ ∫ υ, g₁ υ := integral_nonneg fun υ => by positivity
  have hg2n : 0 ≤ ∫ α, g₂ α := integral_nonneg fun α => by positivity
  have hc0 : 0 ≤ ‖((2 * Real.pi : ℂ) ^ (h + 2))⁻¹‖ * R ^ (3 * y' + W.ι i) := by positivity
  calc ‖((2 * Real.pi : ℂ) ^ (h + 2))⁻¹‖ * R ^ (3 * y' + W.ι i) * ((∫ υ, g₁ υ) * ∫ α, g₂ α)
      ≤ ‖((2 * Real.pi : ℂ) ^ (h + 2))⁻¹‖ * R ^ (3 * y' + W.ι i) *
        ((K₁ * ((1 + ArtinGalois.A9.lX W i / 20 + ((2 * ArtinGalois.HankelTransformContinuation.aa B + 3) * ArtinGalois.A9.lX W i + 1)) *
          Real.exp ((y' + W.ι i - u.re) * (1 + ArtinGalois.A9.lX W i / 20)))) * (K₂ / (3 * y' + W.ι i))) := by
        gcongr
    _ = _ := by ring

end ArtinGaloisProofs.NonemptyConfigurationTerms
