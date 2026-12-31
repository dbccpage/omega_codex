import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.MellinKernels

open Complex

noncomputable section
namespace GeneralLinearForms.Proofs₂.RealOrComplexCharacters
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜]

lemma cc_re (x : 𝕜) : (cc x).re = RCLike.re x := by simp [cc]
lemma cc_im (x : 𝕜) : (cc x).im = RCLike.im x := by simp [cc]

lemma cc_add (x y : 𝕜) : cc (x + y) = cc x + cc y := by
  apply Complex.ext <;> simp [cc_re, cc_im]

lemma cc_mul (x y : 𝕜) : cc (x * y) = cc x * cc y := by
  apply Complex.ext <;> simp [cc_re, cc_im, RCLike.mul_re, RCLike.mul_im]

lemma cc_norm (x : 𝕜) : ‖cc x‖ = ‖x‖ := by
  have h : ‖cc x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [RCLike.norm_sq_eq_def, RCLike.norm_sq_eq_def]
    simp [cc_re, cc_im]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

lemma cc_inj : Function.Injective (cc : 𝕜 → ℂ) := by
  intro x y h
  apply RCLike.ext
  · rw [← cc_re, ← cc_re, h]
  · rw [← cc_im, ← cc_im, h]

lemma cc_smul (r : ℝ) (x : 𝕜) : cc (r • x) = r • cc x := by
  apply Complex.ext <;> simp [cc_re, cc_im, RCLike.smul_re, RCLike.smul_im]

lemma cc_surj (h : RCLike.im (RCLike.I : 𝕜) = 1) : Function.Surjective (cc : 𝕜 → ℂ) := by
  intro z
  refine ⟨(z.re : 𝕜) + (z.im : 𝕜) * RCLike.I, ?_⟩
  apply Complex.ext <;> simp [cc_re, cc_im, h]

theorem main : St_rc := by
  intro 𝕜 _
  refine ⟨fun x y => ⟨cc_add x y, cc_mul x y, cc_norm x⟩, ?_, ?_, ?_⟩
  · apply Complex.ext <;> simp [cc_re, cc_im]
  · unfold cc
    fun_prop
  · rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h | h
    · left
      refine ⟨?_, fun x => RCLike.im_eq_zero h x⟩
      unfold dd
      rw [(RCLike.realLinearIsometryEquiv h).toLinearEquiv.finrank_eq]
      simp
    · right
      have hb : Function.Bijective (cc : 𝕜 → ℂ) := ⟨cc_inj, cc_surj h⟩
      refine ⟨?_, hb⟩
      unfold dd
      let f : 𝕜 →ₗ[ℝ] ℂ := { toFun := cc, map_add' := cc_add, map_smul' := fun r x => cc_smul r x }
      rw [(LinearEquiv.ofBijective f hb).finrank_eq, Complex.finrank_real_complex]

end GeneralLinearForms.Proofs₂.RealOrComplexCharacters
