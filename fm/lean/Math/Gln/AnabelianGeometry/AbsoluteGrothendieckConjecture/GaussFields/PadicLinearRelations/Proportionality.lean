import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.PadicLinearRelations.Statement

namespace AbsoluteGrothendieck.GaussFields.PadicLinearRelations

universe u v w

open scoped BigOperators Matrix

theorem eq_ratio_mul_of_padic_linear_relations {p : ℕ} [Fact p.Prime] {F : Type u} [Field F] (zp : ℤ_[p] →+* F)
    (hzp : Function.Injective zp) {J : Type v} [Fintype J] (ω : J → ℤ_[p]) (Ω : J → F)
    (hψ : ∀ ψ : J → ℤ_[p], ∑ j, ψ j * ω j = 0 → ∑ j, zp (ψ j) * Ω j = 0)
    (j0 : J) (h0 : ω j0 ≠ 0) (j : J) :
    Ω j = (Ω j0 / zp (ω j0)) * zp (ω j) := by
  classical
  have hz0 : zp (ω j0) ≠ 0 := by
    intro h; apply h0; apply hzp; rw [h, map_zero]
  have key := hψ (fun k => (if k = j then ω j0 else 0) - (if k = j0 then ω j else 0)) (by
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    ring)
  simp only [map_sub, sub_mul, Finset.sum_sub_distrib, apply_ite zp, map_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at key
  rw [div_mul_eq_mul_div, eq_div_iff hz0]
  linear_combination key

theorem padicLineProportionality_thm : padicLineProportionality := by
  intro p _ F _ zp hzp J _ ω Ω hω hψ
  obtain ⟨j0, h0⟩ := Function.ne_iff.mp hω
  exact ⟨Ω j0 / zp (ω j0), eq_ratio_mul_of_padic_linear_relations zp hzp ω Ω hψ j0 h0⟩

theorem padicLineVanishing_thm : padicLineVanishing := by
  intro p _ F _ zp hzp J _ ω Ω hω hψ G ρ R χ hfix hR hRω hT
  obtain ⟨j0, h0⟩ := Function.ne_iff.mp hω
  replace h0 : ω j0 ≠ 0 := h0
  have hz0 : zp (ω j0) ≠ 0 := by
    intro h; apply h0; apply hzp; rw [h, map_zero]
  obtain ⟨ζ, hΩ⟩ := padicLineProportionality_thm p F zp hzp J ω Ω hω hψ
  have hζ : ζ = 0 := by
    apply hT
    intro σ
    have e1 := congrFun (hR σ) j0
    have e2 := congrFun (hRω σ) j0
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at e1 e2
    have hs : ∑ k, zp (R σ j0 k) * Ω k = ζ * zp (∑ k, R σ j0 k * ω k) := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hΩ k, map_mul]; ring
    rw [hs, e2, map_mul, hΩ j0, map_mul, hfix] at e1
    apply mul_right_cancel₀ hz0
    linear_combination e1
  funext j
  rw [hΩ j, hζ, zero_mul, Pi.zero_apply]

end AbsoluteGrothendieck.GaussFields.PadicLinearRelations
