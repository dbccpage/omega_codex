import Mathlib

namespace PadicSections
namespace G
namespace UltralimitFunctionField

theorem valuation_eq_iff_mul_inv_mem {E : Type} [Field E] (W : ValuationSubring E) {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) :
    W.valuation a = W.valuation b ↔ a * b⁻¹ ∈ W ∧ b * a⁻¹ ∈ W := by
  rw [← W.valuation_le_one_iff, ← W.valuation_le_one_iff, map_mul, map_mul, map_inv₀, map_inv₀]
  have ha' : W.valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have hb' : W.valuation b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  rw [mul_inv_le_iff₀ (zero_lt_iff.2 hb'), one_mul, mul_inv_le_iff₀ (zero_lt_iff.2 ha'), one_mul]
  exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩

theorem valuationSubring_comap_ne_top_of_isAlgebraic₅ {F E : Type} [Field F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
    (W : ValuationSubring E) (hW : W ≠ ⊤) : W.comap (algebraMap F E) ≠ ⊤ := by
  intro htop
  obtain ⟨a, ha⟩ : ∃ a : E, a ∉ W := by
    by_contra h
    push Not at h
    exact hW (eq_top_iff.2 fun x _ => h x)
  have ha0 : a ≠ 0 := fun h => ha (h ▸ W.zero_mem)
  have hinvW : a⁻¹ ∈ W := (W.mem_or_inv_mem a).resolve_left ha
  have hall : ∀ c : F, algebraMap F E c ∈ W := fun c => by
    have : c ∈ W.comap (algebraMap F E) := htop ▸ trivial
    exact this
  set y := a⁻¹ with hy
  have hy0 : y ≠ 0 := inv_ne_zero ha0
  have hyint : IsIntegral F y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  set p := minpoly F y
  have hc0 : p.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hyint hy0
  have hpy : Polynomial.eval₂ (algebraMap F E) y p = 0 := minpoly.aeval F y
  have hsplit : p = p.divX * Polynomial.X + Polynomial.C (p.coeff 0) := (Polynomial.divX_mul_X_add p).symm
  have hq : Polynomial.eval₂ (algebraMap F E) y p.divX ∈ W := by
    rw [Polynomial.eval₂_eq_sum]
    exact Subring.sum_mem W.toSubring fun n _ => W.mul_mem _ _ (hall _) (W.pow_mem hinvW n)
  have hrel : algebraMap F E (p.coeff 0) = -(Polynomial.eval₂ (algebraMap F E) y p.divX * y) := by
    have := hpy
    rw [hsplit, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C] at this
    linear_combination this
  have hvy : W.valuation y < 1 := by
    rw [hy, map_inv₀]
    have : 1 < W.valuation a := by
      by_contra h; push Not at h; exact ha ((W.valuation_le_one_iff a).1 h)
    exact inv_lt_one_of_one_lt₀ this
  have hv1 : W.valuation (algebraMap F E (p.coeff 0)) < 1 := by
    rw [hrel, Valuation.map_neg, map_mul]
    calc W.valuation (Polynomial.eval₂ (algebraMap F E) y p.divX) * W.valuation y
        ≤ 1 * W.valuation y := mul_le_mul' ((W.valuation_le_one_iff _).2 hq) le_rfl
      _ < 1 := by rw [one_mul]; exact hvy
  have hinv := (W.valuation_le_one_iff _).2 (hall (p.coeff 0)⁻¹)
  rw [map_inv₀, map_inv₀] at hinv
  have hne : W.valuation (algebraMap F E (p.coeff 0)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hc0)
  exact absurd ((inv_le_one₀ (zero_lt_iff.2 hne)).1 hinv) (not_le.2 hv1)

end UltralimitFunctionField
end G
end PadicSections
