import Gln.AnabelianGeometry.Foundations.TraceFormula.NormMap.DivisorNorm
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open FunctionFieldLFunctionRoots
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {X : Ce ka K}

theorem isDivOf_of_isDivOf_divisorPullback (hX : X.IsValidConstantExtension) {y D} (h0 : y ≠ 0) (h : B.IsDivOf X.kb X.L (algebraMap K X.L y) (DivisorPullback hX D)) : B.IsDivOf ka K y D := by
  have := constantExtension_finite_base hX
  have := hX.1
  obtain ⟨E, hE⟩ := (base_holds _ _ hX.2.1).2.2.2.2.1 y h0
  rwa [divisorPullback_injective hX (isDivOf_unique_of_exists_unif₂ (base_holds _ _ hX.2.2.1).1 h (isDivOf_divisorPullback hX hE))]

theorem exists_norm_mul_const_eq (hX : X.IsValidConstantExtension) {y D f D'} (h0 : f ≠ 0) (hy : B.IsDivOf ka K y D) (hf : B.IsDivOf X.kb X.L f D') (h : DivisorPullback hX D = DivisorNormEnd hX D') :
    ∃ d : X.kb, Algebra.norm K (f * algebraMap _ _ d) = y := by
  have := constantExtension_finite_base hX
  obtain ⟨_, -⟩ := isGalois_and_zpowers_eq_top hX
  have h1 : Algebra.norm K f ≠ 0 := Algebra.norm_ne_zero_iff.2 h0
  have h2 := isDivOf_mul₁₀ hy (isDivOf_inv₁₁ (isDivOf_of_isDivOf_divisorPullback hX h1 (h ▸ isDivOf_norm_divisorNormEnd hX hf)))
  rw [add_neg_cancel] at h2
  obtain ⟨c, hc⟩ := mem_constants_of_divisor_eq_zero hX.2.1 h2
  obtain ⟨d, hd⟩ := exists_norm_const_eq hX c
  exact ⟨d, by rw [map_mul, hd, hc]; field_simp⟩

theorem normUpToConstant_of_premises : E0 → HilbertNinetyModulo → BaseChangeNormSecondClaim := by
  intro _ _ ka K _ _ _ X Om _ _ k hX _
  have := hX.1
  have hb := base_holds _ _ hX.2.2.1
  refine ⟨fun D' ⟨f, h0, hf⟩ => ?_, fun D D' h => ?_⟩
  · have h1 := isDivOf_pow_divisorGaloisAction hX 1 hf
    rw [pow_one, pow_one, map_sub, divisorGaloisAction_mapDomain_pl] at h1
    obtain ⟨d, hd⟩ := exists_norm_mul_const_eq hX (y := 1) (D := 0) (by simpa using h0) (fun V t _ => by simp) h1 (by simp [divisorNormEnd_divisorGaloisAction])
    obtain ⟨y, hy⟩ := hilbert90_constantExtension hX hd
    have d0 : d ≠ 0 := fun h => by simp [h] at hy
    obtain ⟨E, hE⟩ := hb.2.2.2.2.1 y y.ne_zero
    have h2 := isDivOf_mul₁₀ hE (isDivOf_inv₁₁ (isDivOf_pow_divisorGaloisAction hX 1 hE))
    rw [pow_one, pow_one, ← div_eq_mul_inv, hy] at h2
    have h3 := isDivOf_unique_of_exists_unif₂ hb.1 h2 (isDivOf_mul₁₀ h1 (isDivOf_algebraMap_zero₇ d0))
    obtain ⟨D, hD⟩ := exists_divisorPullback_eq_of_fixed hX (D' := D' - E) (by rw [map_sub]; linear_combination (norm := abel) h3)
    exact ⟨D, _, (pb_iff_divisorPullback_eq hX).2 hD, by rw [sub_sub_cancel_left]; exact neg_mem ⟨y, y.ne_zero, hE⟩⟩
  · obtain rfl := (pb_iff_divisorPullback_eq hX).1 h
    refine ⟨fun ⟨f, h0, hf⟩ => ?_, fun ⟨y, h0, hy⟩ => ⟨_, by simpa using h0, isDivOf_divisorPullback hX hy⟩⟩
    by_contra hn
    refine h0 (mem_of_conjugates_mem hX (X.kb ∙ f) ⊥ (fun j _ => ?_) fun y hy => ?_)
    · have h2 := isDivOf_mul₁₀ (isDivOf_pow_divisorGaloisAction hX j hf) (isDivOf_inv₁₁ hf)
      rw [divisorGaloisAction_pow_divisorPullback, add_neg_cancel] at h2
      obtain ⟨c, hc⟩ := mem_constants_of_divisor_eq_zero hX.2.2.1 h2
      exact Submodule.mem_span_singleton.2 ⟨c, by rw [Algebra.smul_def, hc]; field_simp⟩
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hy
      by_contra h1
      have h2 := isDivOf_mul₁₀ (isDivOf_algebraMap_zero₇ (c := c) fun h => h1 (by simp [← hc, h])) hf
      rw [← Algebra.smul_def, hc, zero_add] at h2
      have h3 : y ≠ 0 := fun h => h1 (by simp [h])
      exact hn ⟨y, h3, isDivOf_of_isDivOf_divisorPullback hX h3 h2⟩
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
