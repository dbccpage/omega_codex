import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.ValuationBasic

noncomputable section

open Polynomial

namespace PadicSections
namespace J

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem const_eq_zero_of_valuation_lt_one₃ (V : PadicSections.B.HPlace K F) {c : K} (h : V.1.valuation (algebraMap K F c) < 1) :
    c = 0 := by
  by_contra hc
  rw [PadicSections.K.PlaceChartPoint.cval V c hc] at h
  exact lt_irrefl _ h

theorem const_unique_of_valuation_sub_lt_one₂ (V : PadicSections.B.HPlace K F) {z : F} {a a' : K}
    (h : V.1.valuation (z - algebraMap K F a) < 1) (h' : V.1.valuation (z - algebraMap K F a') < 1) :
    a = a' := by
  have e : algebraMap K F (a' - a) = (z - algebraMap K F a) - (z - algebraMap K F a') := by
    rw [map_sub]; ring
  have h2 : V.1.valuation (algebraMap K F (a' - a)) < 1 := by
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h h')
  exact (sub_eq_zero.1 (const_eq_zero_of_valuation_lt_one₃ V h2)).symm

theorem sq_eq_eval_of_valuation_sub_lt_one (V : PadicSections.B.HPlace K F) {X0 Y0 : F} {G : K[X]} (heq : Y0 ^ 2 = aeval X0 G)
    {a b : K} (ha : V.1.valuation (X0 - algebraMap K F a) < 1)
    (hb : V.1.valuation (Y0 - algebraMap K F b) < 1) : b ^ 2 = G.eval a := by
  have h1 := PadicSections.K.PlaceChartPoint.aeval_sub V ha G
  have hY : V.1.valuation (Y0 + algebraMap K F b) ≤ 1 := by
    have : Y0 + algebraMap K F b = (Y0 - algebraMap K F b) + algebraMap K F (2 * b) := by
      rw [map_mul, map_ofNat]; ring
    rw [this]
    exact (Valuation.map_add _ _ _).trans (max_le hb.le (PadicSections.K.PlaceChartPoint.cle V _))
  have h2 : V.1.valuation (Y0 ^ 2 - algebraMap K F (b ^ 2)) < 1 := by
    have : Y0 ^ 2 - algebraMap K F (b ^ 2) = (Y0 - algebraMap K F b) * (Y0 + algebraMap K F b) := by
      rw [map_pow]; ring
    rw [this]
    exact PadicSections.K.PlaceChartPoint.mul_lt V hb hY
  have e : algebraMap K F (b ^ 2 - G.eval a) =
      (aeval X0 G - algebraMap K F (G.eval a)) - (Y0 ^ 2 - algebraMap K F (b ^ 2)) := by
    rw [heq, map_sub]; ring
  have h3 : V.1.valuation (algebraMap K F (b ^ 2 - G.eval a)) < 1 := by
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)
  exact sub_eq_zero.1 (const_eq_zero_of_valuation_lt_one₃ V h3)

end J
end PadicSections

end
