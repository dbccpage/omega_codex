import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.LineAutomorphismStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.RationalFunctionGenerator.Main

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField Polynomial
section
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {s : Ω} {φ : Ω ≃ₐ[k] Ω}
theorem adjoin_simple_affine {a : k} (a0 : a ≠ 0) (b : k) : k⟮algebraMap k Ω a * s + algebraMap k Ω b⟯ = k⟮s⟯ := by
  refine le_antisymm (adjoin_simple_le_iff.2 (add_mem (mul_mem (_root_.algebraMap_mem _ a) (mem_adjoin_simple_self k s)) (_root_.algebraMap_mem _ b))) (adjoin_simple_le_iff.2 ?_)
  simpa [a0] using div_mem (sub_mem (mem_adjoin_simple_self k (algebraMap k Ω a * s + algebraMap k Ω b)) (_root_.algebraMap_mem _ b)) (_root_.algebraMap_mem _ a)
theorem adjoin_simple_inv_eq₂ : k⟮s⁻¹⟯ = k⟮s⟯ :=
  le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k s))) (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self k s⁻¹)))
theorem exists_generator_translation_or_scaling {a b : k} (h : φ s = algebraMap k Ω a * s + algebraMap k Ω b) : ∃ w, k⟮w⟯ = k⟮s⟯ ∧ (φ w = w + 1 ∨ ∃ c : k, φ w = c • w) := by
  obtain rfl | a1 := eq_or_ne a 1
  · obtain rfl | b0 := eq_or_ne b 0
    · exact ⟨s, rfl, .inr ⟨1, by simpa using h⟩⟩
    · exact ⟨_, adjoin_simple_affine (inv_ne_zero b0) 0, .inl (by simp [h, mul_add, b0])⟩
  refine ⟨_, adjoin_simple_affine one_ne_zero (b / (a - 1)), .inr ⟨a, ?_⟩⟩
  have := congrArg (algebraMap k Ω) (div_mul_cancel₀ b (sub_ne_zero.2 a1))
  rw [map_mul, map_sub, map_one] at this
  rw [map_one, one_mul, map_add, φ.commutes, h, Algebra.smul_def]
  linear_combination -this
end
theorem lineAutomorphismNormalForm_holds : LineAutomorphismNormalForm := by
  intro k Ω _ _ _ _ _ t φ ht e
  obtain ⟨a, b, c, d, n, h⟩ := AbsoluteGenusZero.metabelianQuotients_holds₄ k Ω t (φ t) ht (by rw [e])
  simp only [Algebra.smul_def] at h
  obtain rfl | c0 := eq_or_ne c 0
  · have d0 : algebraMap k Ω d ≠ 0 := (_root_.map_ne_zero _).2 (by rintro rfl; simp at n)
    have w : φ t = algebraMap k Ω (a / d) * t + algebraMap k Ω (b / d) := by
      rw [map_zero, zero_mul, zero_add] at h
      rw [map_div₀, map_div₀, eq_div_of_mul_eq d0 h]; ring
    refine ⟨exists_generator_translation_or_scaling w, fun ψ u v => ⟨b / d, ?_⟩⟩
    rw [w, map_add, map_mul, ψ.commutes, ψ.commutes, u] at v
    rw [w, show algebraMap k Ω (a / d) = 1 by linear_combination v, one_mul]
  refine ⟨?_, fun ψ u v => absurd ⟨C (c * c) * X ^ 2 + C (c * (c + 2 * d)) * X + C (c * b - d * (a - c - d)), fun z => ?_, ?_⟩ ht⟩
  · obtain ⟨r, o⟩ := IsAlgClosed.exists_root (C c * X ^ 2 + C (d - a) * X + C (-b)) (by rw [degree_quadratic c0]; decide)
    simp only [IsRoot.def, eval_add, eval_mul, eval_C, eval_pow, eval_X] at o
    have f : a - r * c ≠ 0 := fun z => n (by linear_combination (d + r * c) * z + c * o)
    have f' : algebraMap k Ω a - algebraMap k Ω r * algebraMap k Ω c ≠ 0 := by rw [← map_mul, ← map_sub]; exact (_root_.map_ne_zero _).2 f
    have g : t - algebraMap k Ω r ≠ 0 := fun z => ht (sub_eq_zero.1 z ▸ isAlgebraic_algebraMap r)
    have o' := congrArg (algebraMap k Ω) o
    simp only [map_add, map_mul, map_sub, map_pow, map_neg, map_zero] at o'
    obtain ⟨w, x, y⟩ := exists_generator_translation_or_scaling (φ := φ) (s := (t - algebraMap k Ω r)⁻¹) (a := (c * r + d) / (a - r * c)) (b := c / (a - r * c)) (by
      simp only [map_inv₀, map_sub, φ.commutes, map_div₀, map_add, map_mul]
      refine inv_eq_of_mul_eq_one_right ?_
      field_simp
      linear_combination h - o')
    exact ⟨w, x.trans (adjoin_simple_inv_eq₂.trans (by simpa [sub_eq_add_neg] using adjoin_simple_affine (s := t) one_ne_zero (-r))), y⟩
  · have := degree_quadratic (b := c * (c + 2 * d)) (c := c * b - d * (a - c - d)) (mul_ne_zero c0 c0)
    rw [z] at this
    exact absurd this (by simp)
  · have h' := congrArg ψ h
    simp only [map_add, map_mul, ψ.commutes, u, v] at h'
    simp only [map_add, map_mul, map_sub, map_pow, aeval_C, aeval_X, map_ofNat]
    linear_combination (algebraMap k Ω c * t + algebraMap k Ω d) * (h' - h) - algebraMap k Ω c * h
end ProPGrothendieck.Birational₂
