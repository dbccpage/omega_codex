import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Statements
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli.Abel.RealProjection

open scoped InnerProductSpace

private lemma map_eq_zero_of_mem_closure {H F : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (X : Set H) (Φ : H →L[ℝ] F)
    (h : ∀ x ∈ X, Φ x = 0) {y : H} (hy : y ∈ (Submodule.span ℝ X).topologicalClosure) : Φ y = 0 := by
  have hle : (Submodule.span ℝ X).topologicalClosure ≤ LinearMap.ker (Φ : H →ₗ[ℝ] F) :=
    Submodule.topologicalClosure_minimal _
      (by rw [Submodule.span_le]; intro x hx; exact h x hx) Φ.isClosed_ker
  exact hle hy

theorem exists_real_projection {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (X : Set H) (g : H) (hX : ∀ x ∈ X, ∀ y ∈ X, (⟪x, y⟫_ℂ).im = 0) :
    ∃ w : H, (∀ x ∈ X, ⟪x, w⟫_ℂ = ((⟪x, g⟫_ℂ).re : ℂ)) ∧
      ∀ Φ : H →L[ℝ] ℂ, (∀ x ∈ X, Φ x = 0) → Φ w = 0 := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  set K : Submodule ℝ H := (Submodule.span ℝ X).topologicalClosure with hK
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  set w := Submodule.starProjection (𝕜 := ℝ) K g with hw
  have hwK : w ∈ K := Submodule.starProjection_apply_mem (𝕜 := ℝ) K g
  have hXK : ∀ x ∈ X, x ∈ K := fun x hx =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span hx)
  refine ⟨w, fun x hx => ?_, fun Φ hΦ => map_eq_zero_of_mem_closure X Φ hΦ hwK⟩
  apply Complex.ext
  · have h1 : ⟪g - w, x⟫_ℝ = 0 := Submodule.starProjection_inner_eq_zero (𝕜 := ℝ) (K := K) g x (hXK x hx)
    have h2 : ⟪x, g - w⟫_ℝ = 0 := by rw [real_inner_comm]; exact h1
    rw [inner_sub_right, real_inner_eq_re_inner, real_inner_eq_re_inner] at h2
    simp only [RCLike.re_to_complex] at h2
    simp only [Complex.ofReal_re]
    linarith
  · have h3 : ⟪(Complex.I : ℂ) • x, w⟫_ℝ = 0 := by
      have := map_eq_zero_of_mem_closure X (innerSL ℝ ((Complex.I : ℂ) • x)) (fun y hy => by
        rw [innerSL_apply_apply, real_inner_eq_re_inner, inner_smul_left]
        simp [Complex.mul_re, hX x hx y hy]) hwK
      simpa [innerSL_apply_apply] using this
    rw [real_inner_eq_re_inner, inner_smul_left] at h3
    simpa [Complex.mul_re] using h3

end AbcNumberFields.Torelli.Abel.RealProjection
