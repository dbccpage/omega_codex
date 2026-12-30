import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem GrdNineCIdF_loc {ka F : Type} [Field ka] [Field F] [Algebra ka F] (x : HPlace ka F)
    (f g h : F) (a e : ka) (ha : a ≠ 0) (hfg : f * g = 1)
    (hg : x.1.valuation (g - algebraMap ka F a) < 1) (hh : x.1.valuation (h - algebraMap ka F e) < 1)
    (N : ℕ) : x.1.valuation (h * f ^ N - algebraMap ka F (e * a⁻¹ ^ N)) < 1 ∧
      x.1.valuation (f - algebraMap ka F a⁻¹) < 1 := by
  set v := x.1.valuation
  have hc1 : ∀ c : ka, v (algebraMap ka F c) ≤ 1 := fun c => (x.1.valuation_le_one_iff _).2 (x.2.1 c)
  have hc : ∀ c : ka, c ≠ 0 → v (algebraMap ka F c) = 1 := by
    intro c hc0
    apply le_antisymm (hc1 c)
    by_contra hlt
    rw [not_le] at hlt
    have e1 : v (algebraMap ka F c) * v (algebraMap ka F c⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc0, map_one, map_one]
    have : v (algebraMap ka F c) * v (algebraMap ka F c⁻¹) < 1 :=
      (mul_le_of_le_one_right' (hc1 _)).trans_lt hlt
    rw [e1] at this
    exact lt_irrefl _ this
  set A := algebraMap ka F a with hAdef
  set A' := algebraMap ka F a⁻¹ with hA'def
  have hA : v A = 1 := hc a ha
  have hA' : v A' = 1 := hc _ (inv_ne_zero ha)
  have hAA' : A * A' = 1 := by rw [hAdef, hA'def, ← map_mul, mul_inv_cancel₀ ha, map_one]
  have hg1 : v g = 1 := by
    have e2 : g = (g - A) + A := by ring
    rw [e2, Valuation.map_add_eq_of_lt_right _ (by rw [hA]; exact hg), hA]
  have hf1 : v f = 1 := by
    have e3 : v f * v g = 1 := by rw [← map_mul, hfg, map_one]
    rwa [hg1, mul_one] at e3
  have hfA : v (f - A') < 1 := by
    have e4 : f - A' = (A - g) * f * A' := by linear_combination (-f) * hAA' + A' * hfg
    rw [e4, map_mul, map_mul, hf1, hA', mul_one, mul_one, Valuation.map_sub_swap]
    exact hg
  refine ⟨?_, hfA⟩
  have hpow : ∀ n : ℕ, v (f ^ n - A' ^ n) < 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e5 : f ^ (n + 1) - A' ^ (n + 1) = f * (f ^ n - A' ^ n) + A' ^ n * (f - A') := by ring
      rw [e5]
      refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ ?_)
      · rw [map_mul, hf1, one_mul]; exact ih
      · rw [map_mul, map_pow, hA', one_pow, one_mul]; exact hfA
  have e6 : h * f ^ N - algebraMap ka F (e * a⁻¹ ^ N) =
      (h - algebraMap ka F e) * f ^ N + algebraMap ka F e * (f ^ N - A' ^ N) := by
    rw [map_mul, map_pow]; ring
  rw [e6]
  refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul, map_pow, hf1, one_pow, mul_one]; exact hh
  · rw [map_mul]; exact (mul_le_of_le_one_left' (hc1 e)).trans_lt (hpow N)

end G
end PadicSections
