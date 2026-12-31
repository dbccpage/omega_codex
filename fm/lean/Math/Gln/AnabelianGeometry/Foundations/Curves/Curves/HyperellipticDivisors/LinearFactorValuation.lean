import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.FibreDivisor
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.RamifiedPoints

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace HyperellipticPrincipalDivisors

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {f : K[X]}

theorem not_both (C : KCurve K F f) (g : ℕ) (V : B.HPlace K F) {a b w : K} (h : C.IsFirstChartPoint V a b)
    (h' : C.IsSecondChartPoint g V 0 w) : False := by
  have hx := mem_of_sub V h.1
  have hu : V.1.valuation C.x⁻¹ < 1 := by simpa using h'.1
  have e : V.1.valuation (C.x * C.x⁻¹) = 1 := by rw [mul_inv_cancel₀ (x_ne_zero C), map_one]
  rw [map_mul] at e
  have := lt_of_le_of_lt (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 hx)) hu
  rw [e] at this
  exact lt_irrefl _ this

theorem same_a (C : KCurve K F f) (V : B.HPlace K F) {a a' b b' : K} (h : C.IsFirstChartPoint V a b)
    (h' : C.IsFirstChartPoint V a' b') : a' = a := by
  have e : algebraMap K F (a - a') = (C.x - algebraMap K F a') - (C.x - algebraMap K F a) := by
    rw [map_sub]; ring
  have h3 : V.1.valuation (algebraMap K F (a - a')) < 1 := by
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h'.1 h.1)
  exact (sub_eq_zero.1 (const_eq_zero V h3)).symm

theorem val_lin_aff (C : KCurve K F f) (V : B.HPlace K F) {a a' b' : K} (h : C.IsFirstChartPoint V a' b')
    (ha : a' ≠ a) : V.1.valuation (C.x - algebraMap K F a) = 1 := by
  have hc : a' - a ≠ 0 := sub_ne_zero.2 ha
  rw [← const_val V hc]
  apply Valuation.map_eq_of_sub_lt
  rw [const_val V hc, show C.x - algebraMap K F a - algebraMap K F (a' - a) =
    C.x - algebraMap K F a' by rw [map_sub]; ring]
  exact h.1

theorem val_lin_inf (C : KCurve K F f) (V : B.HPlace K F) (a : K)
    (hu : V.1.valuation C.x⁻¹ < 1) :
    V.1.valuation (C.x - algebraMap K F a) = (V.1.valuation C.x⁻¹)⁻¹ := by
  have hx0 := x_ne_zero C
  have e : C.x - algebraMap K F a = C.x * (1 - algebraMap K F a * C.x⁻¹) := by
    field_simp
  have h1 : V.1.valuation (1 - algebraMap K F a * C.x⁻¹) = 1 := by
    rw [← map_one V.1.valuation]
    apply Valuation.map_eq_of_sub_lt
    rw [map_one, show 1 - algebraMap K F a * C.x⁻¹ - 1 = -(algebraMap K F a * C.x⁻¹) by ring,
      Valuation.map_neg, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 a))) hu
  rw [e, map_mul, h1, mul_one, map_inv₀, inv_inv]

end HyperellipticPrincipalDivisors
end K
end PadicSections
