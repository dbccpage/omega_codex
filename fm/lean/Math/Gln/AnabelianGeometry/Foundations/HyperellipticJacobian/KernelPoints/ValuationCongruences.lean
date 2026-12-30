import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.ValuationBasic

noncomputable section

open Polynomial

namespace PadicSections
namespace J

universe u

section
variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem const_eq_of_valuation_sub_lt_one₂ (V : PadicSections.B.HPlace K F) {z : F} {c c' : K}
    (h : V.1.valuation (z - algebraMap K F c) < 1) (h' : V.1.valuation (z - algebraMap K F c') < 1) :
    c = c' := by
  by_contra hne
  have hs : V.1.valuation (algebraMap K F (c' - c)) < 1 := by
    have e : algebraMap K F (c' - c) = (z - algebraMap K F c) - (z - algebraMap K F c') := by
      rw [map_sub]; ring
    rw [e]; exact lt_of_le_of_lt (V.1.valuation.map_sub _ _) (max_lt h h')
  rw [PadicSections.K.PlaceChartPoint.cval V _ (sub_ne_zero.2 (Ne.symm hne))] at hs
  exact lt_irrefl _ hs

theorem valuation_mul_sub_const_lt_one₂ (V : PadicSections.B.HPlace K F) {z z' : F} {c c' : K}
    (h : V.1.valuation (z - algebraMap K F c) < 1) (h' : V.1.valuation (z' - algebraMap K F c') < 1) :
    V.1.valuation (z * z' - algebraMap K F (c * c')) < 1 := by
  have e : z * z' - algebraMap K F (c * c') =
      (z' - algebraMap K F c') * z + (z - algebraMap K F c) * algebraMap K F c' := by
    rw [map_mul]; ring
  rw [e]
  exact lt_of_le_of_lt (V.1.valuation.map_add _ _)
    (max_lt (PadicSections.K.PlaceChartPoint.mul_lt V h' (PadicSections.K.PlaceChartPoint.le_of_lt_sub V h))
      (PadicSections.K.PlaceChartPoint.mul_lt V h (PadicSections.K.PlaceChartPoint.cle V c')))

theorem valuation_pow_sub_const_lt_one (V : PadicSections.B.HPlace K F) {z : F} {c : K}
    (h : V.1.valuation (z - algebraMap K F c) < 1) (n : ℕ) :
    V.1.valuation (z ^ n - algebraMap K F (c ^ n)) < 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact valuation_mul_sub_const_lt_one₂ V ih h

theorem valuation_inv_sub_const_lt_one (V : PadicSections.B.HPlace K F) {z : F} {c : K} (hc : c ≠ 0)
    (h : V.1.valuation (z - algebraMap K F c) < 1) :
    V.1.valuation (z⁻¹ - algebraMap K F c⁻¹) < 1 := by
  have hc1 := PadicSections.K.PlaceChartPoint.cval V c hc
  have hz1 : V.1.valuation z = 1 := by
    rw [← hc1]; exact Valuation.map_eq_of_sub_lt _ (by rw [hc1]; exact h)
  have hz : z ≠ 0 := by intro h0; rw [h0, map_zero] at hz1; exact zero_ne_one hz1
  have hc' : algebraMap K F c ≠ 0 := by
    intro h0; rw [h0, map_zero] at hc1; exact zero_ne_one hc1
  have e : z⁻¹ - algebraMap K F c⁻¹ = -(z - algebraMap K F c) * z⁻¹ * (algebraMap K F c)⁻¹ := by
    rw [map_inv₀]; field_simp; ring
  rw [e, map_mul, map_mul, Valuation.map_neg, map_inv₀, map_inv₀, hz1, hc1]
  simpa using h

end
