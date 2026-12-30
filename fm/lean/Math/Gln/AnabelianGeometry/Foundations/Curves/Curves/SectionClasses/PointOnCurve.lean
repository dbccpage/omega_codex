import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Curves.SectionClasses.CoordinatesOfPlace

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

section Gen

variable {Om F : Type u} [Field Om] [Field F] [Algebra Om F] {f : Om[X]}

theorem hyperelliptic_x_ne_zero (C : KCurve Om F f) : C.x ≠ 0 := fun h => C.tr (by rw [h]; exact isAlgebraic_zero)

theorem S4Nrm2_on (C : KCurve Om F f) (V : B.HPlace Om F) (a b : Om) (h : C.IsFirstChartPoint V a b) :
    b ^ 2 = f.eval a := by
  have h1 := S4Nrm1_poly V C.x a h.1 f
  have h2 := S4Nrm1_poly V C.y b h.2 (X ^ 2)
  simp only [aeval_X_pow, eval_pow, eval_X] at h2
  have e : algebraMap Om F (b ^ 2 - f.eval a) =
      (aeval C.x f - algebraMap Om F (f.eval a)) - (C.y ^ 2 - algebraMap Om F (b ^ 2)) := by
    rw [C.eq, map_sub]; ring
  have h3 : V.1.valuation (algebraMap Om F (b ^ 2 - f.eval a)) < 1 := by
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)
  exact sub_eq_zero.1 (S4Nrm1_cst V _ h3)

theorem secondChart_point_on_curve (C : KCurve Om F f) (g : ℕ) (hd : f.natDegree ≤ 2 * g + 2) (V : B.HPlace Om F)
    (u w : Om) (h : C.IsSecondChartPoint g V u w) :
    w ^ 2 = ∑ i ∈ Finset.range (2 * g + 3), f.coeff i * u ^ (2 * g + 2 - i) := by
  set q : Om[X] := ∑ i ∈ Finset.range (2 * g + 3), Polynomial.C (f.coeff i) * X ^ (2 * g + 2 - i)
    with hq
  have hx := hyperelliptic_x_ne_zero C
  have key : (C.y / C.x ^ (g + 1)) ^ 2 = aeval C.x⁻¹ q := by
    rw [div_pow, C.eq, aeval_eq_sum_range' (n := 2 * g + 3) (by omega), Finset.sum_div, hq,
      map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ 2 * g + 2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def, ← pow_mul,
      show (g + 1) * 2 = i + (2 * g + 2 - i) by omega, pow_add, inv_pow]
    field_simp
  have h1 := S4Nrm1_poly V C.x⁻¹ u h.1 q
  have h2 := S4Nrm1_poly V (C.y / C.x ^ (g + 1)) w h.2 (X ^ 2)
  simp only [aeval_X_pow, eval_pow, eval_X] at h2
  have hev : q.eval u = ∑ i ∈ Finset.range (2 * g + 3), f.coeff i * u ^ (2 * g + 2 - i) := by
    rw [hq, eval_finsetSum]; simp
  have e : algebraMap Om F (w ^ 2 - q.eval u) =
      (aeval C.x⁻¹ q - algebraMap Om F (q.eval u)) -
        ((C.y / C.x ^ (g + 1)) ^ 2 - algebraMap Om F (w ^ 2)) := by
    rw [key, map_sub]; ring
  have h3 : V.1.valuation (algebraMap Om F (w ^ 2 - q.eval u)) < 1 := by
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)
  rw [← hev]; exact sub_eq_zero.1 (S4Nrm1_cst V _ h3)

theorem coord_mul_eq_one_of_both_charts (C : KCurve Om F f) (g : ℕ) (V : B.HPlace Om F) (a b u w : Om)
    (h1 : C.IsFirstChartPoint V a b) (h2 : C.IsSecondChartPoint g V u w) : a * u = 1 := by
  have hx := hyperelliptic_x_ne_zero C
  have hi1 := S4Nrm1_le1 V C.x⁻¹ u h2.1
  have ha : V.1.valuation (algebraMap Om F a) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 a)
  have e : algebraMap Om F (a * u - 1) =
      algebraMap Om F a * -(C.x⁻¹ - algebraMap Om F u) - (C.x - algebraMap Om F a) * C.x⁻¹ := by
    rw [map_sub, map_mul, map_one]; field_simp; ring
  have h3 : V.1.valuation (algebraMap Om F (a * u - 1)) < 1 := by
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · rw [map_mul, Valuation.map_neg, mul_comm]; exact mul_lt_one_of_lt_of_le h2.1 ha
    · rw [map_mul]; exact mul_lt_one_of_lt_of_le h1.1 hi1
  exact sub_eq_zero.1 (S4Nrm1_cst V _ h3)

end Gen

end K
end PadicSections

end
