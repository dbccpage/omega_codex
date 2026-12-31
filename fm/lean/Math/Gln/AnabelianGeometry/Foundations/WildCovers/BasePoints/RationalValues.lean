import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

universe u

namespace PadicSections
namespace Y

open Polynomial

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem place_valuation_algebraMap_eq_one₂₇ (V : PadicSections.B.HPlace k F) {c : k} (hc : c ≠ 0) :
    V.1.valuation (algebraMap k F c) = 1 := by
  have h1 : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 : V.1.valuation (algebraMap k F c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  have h3 : V.1.valuation (algebraMap k F c) * V.1.valuation (algebraMap k F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  calc (1 : V.1.ValueGroup) = _ := h3.symm
    _ ≤ V.1.valuation (algebraMap k F c) := mul_le_of_le_one_right' h2

theorem valuation_aeval_eq_pow_natTrailingDegree₄ (V : PadicSections.B.HPlace k F) {x : F} (hx0 : x ≠ 0)
    (hx1 : V.1.valuation x < 1) {p : k[X]} (hp : p ≠ 0) :
    V.1.valuation (aeval x p) = V.1.valuation x ^ p.natTrailingDegree := by
  classical
  have hv0 : 0 < V.1.valuation x := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hx0
  have hterm : ∀ i ∈ p.support, V.1.valuation (algebraMap k F (p.coeff i) * x ^ i) =
      V.1.valuation x ^ i := by
    intro i hi
    rw [map_mul, map_pow, place_valuation_algebraMap_eq_one₂₇ V (Polynomial.mem_support_iff.1 hi), one_mul]
  have hsum : aeval x p = ∑ i ∈ p.support, algebraMap k F (p.coeff i) * x ^ i := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  have hm := natTrailingDegree_mem_support_of_nonzero hp
  rw [hsum, Valuation.map_sum_eq_of_lt _ hm, hterm _ hm]
  intro i hi
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
  rw [hterm _ hi.1, hterm _ hm]
  exact pow_lt_pow_right_of_lt_one₀ hv0 hx1
    (lt_of_le_of_ne (natTrailingDegree_le_of_mem_supp _ hi.1) (Ne.symm hi.2))

theorem Val_adj (V : PadicSections.B.HPlace k F) {x : F} (hx0 : x ≠ 0)
    (hx1 : V.1.valuation x < 1) {φ : F} (hφ : φ ∈ IntermediateField.adjoin k ({x} : Set F))
    (hφ0 : φ ≠ 0) : ∃ n : ℤ, V.1.valuation φ = V.1.valuation x ^ n := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := k) (α := x) φ).1 hφ
  have hr : r ≠ 0 := by rintro rfl; simp at hφ0
  have hs : s ≠ 0 := by rintro rfl; simp at hφ0
  refine ⟨(r.natTrailingDegree : ℤ) - s.natTrailingDegree, ?_⟩
  rw [map_div₀, valuation_aeval_eq_pow_natTrailingDegree₄ V hx0 hx1 hr, valuation_aeval_eq_pow_natTrailingDegree₄ V hx0 hx1 hs,
    zpow_sub₀ ((Valuation.ne_zero_iff _).2 hx0), zpow_natCast, zpow_natCast]

end Y
end PadicSections
