import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.SecondChart
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.FirstChart

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem const_eq_of_valuation_sub_lt_one₃ (V : PadicSections.B.HPlace K F) {z : F} {c c' : K}
    (h : V.1.valuation (z - algebraMap K F c) < 1) (h' : V.1.valuation (z - algebraMap K F c') < 1) :
    c = c' := by
  have e : algebraMap K F (c' - c) = (z - algebraMap K F c) - (z - algebraMap K F c') := by
    rw [map_sub]; ring
  have : V.1.valuation (algebraMap K F (c' - c)) < 1 := by
    rw [e]; exact lt_of_le_of_lt (V.1.valuation.map_sub _ _) (max_lt h h')
  exact (sub_eq_zero.1 (PlaceChartPoint.const_eq V this)).symm

theorem mul_eq_one_of_congr_of_inv_congr (V : PadicSections.B.HPlace K F) {x : F} (hx : x ≠ 0) {a u : K}
    (h : V.1.valuation (x - algebraMap K F a) < 1) (h' : V.1.valuation (x⁻¹ - algebraMap K F u) < 1) :
    a * u = 1 := by
  have e : algebraMap K F (1 - a * u) =
      x * (x⁻¹ - algebraMap K F u) + algebraMap K F u * (x - algebraMap K F a) := by
    rw [map_sub, map_one, map_mul, mul_sub, mul_inv_cancel₀ hx]; ring
  have : V.1.valuation (algebraMap K F (1 - a * u)) < 1 := by
    rw [e]
    refine lt_of_le_of_lt (V.1.valuation.map_add _ _) (max_lt ?_ ?_)
    · rw [mul_comm]; exact PlaceChartPoint.mul_lt V h' (PlaceChartPoint.le_of_lt_sub V h)
    · rw [mul_comm]; exact PlaceChartPoint.mul_lt V h (PlaceChartPoint.cle V u)
  exact (sub_eq_zero.1 (PlaceChartPoint.const_eq V this)).symm

theorem ne_zero_of_isUnif₁₃ (V : PadicSections.B.HPlace K F) {t : F} (ht : PadicSections.B.IsUnif V t) : t ≠ 0 := by
  intro ht0
  have hz : ∃ z : F, z ∉ V.1 := by
    by_contra H
    push Not at H
    exact V.2.2 (eq_top_iff.2 fun z _ => H z)
  obtain ⟨z, hz⟩ := hz
  have hz0 : z ≠ 0 := fun h => hz (h ▸ V.1.zero_mem)
  have h1 : 1 < V.1.valuation z := by
    by_contra hh
    push Not at hh
    exact hz ((V.1.valuation_le_one_iff z).1 hh)
  have h2 : V.1.valuation z⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1
  have h3 := ht.2 z⁻¹ h2
  rw [ht0, map_zero] at h3
  have h4 : V.1.valuation z⁻¹ = 0 := le_antisymm h3 zero_le
  rw [Valuation.zero_iff] at h4
  exact inv_ne_zero hz0 h4

theorem at_firstChart_of_at_secondChart {f : K[X]} (C : KCurve K F f) (g : ℕ) (V : PadicSections.B.HPlace K F) {u w : K}
    (hu : u ≠ 0) (h : C.IsSecondChartPoint g V u w) : C.IsFirstChartPoint V u⁻¹ (w * u⁻¹ ^ (g + 1)) := by
  obtain ⟨h1, h2⟩ := h
  have hx0 := PlaceChartPoint.x_ne C
  have hu' : algebraMap K F u ≠ 0 := (_root_.map_ne_zero _).2 hu
  have hs : V.1.valuation C.x⁻¹ = 1 := by
    rw [← PlaceChartPoint.cval V u hu]
    exact Valuation.map_eq_of_sub_lt _ (by rw [PlaceChartPoint.cval V u hu]; exact h1)
  have hx : V.1.valuation C.x = 1 := by
    have : V.1.valuation C.x * V.1.valuation C.x⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
    rwa [hs, mul_one] at this
  have ex : C.x - algebraMap K F u⁻¹ = (algebraMap K F u - C.x⁻¹) * C.x * algebraMap K F u⁻¹ := by
    rw [map_inv₀]; field_simp
  have hA : V.1.valuation (C.x - algebraMap K F u⁻¹) < 1 := by
    rw [ex]
    have : V.1.valuation (algebraMap K F u - C.x⁻¹) < 1 := by
      rw [Valuation.map_sub_swap]; exact h1
    exact PlaceChartPoint.mul_lt V (PlaceChartPoint.mul_lt V this hx.le) (PlaceChartPoint.cle V _)
  refine ⟨hA, ?_⟩
  have ey : C.y - algebraMap K F (w * u⁻¹ ^ (g + 1)) =
      (C.y / C.x ^ (g + 1) - algebraMap K F w) * C.x ^ (g + 1) + algebraMap K F w *
        (aeval C.x (X ^ (g + 1) : K[X]) - algebraMap K F ((X ^ (g + 1) : K[X]).eval u⁻¹)) := by
    simp only [map_mul, map_pow, map_inv₀, aeval_X, eval_X_pow]
    field_simp; ring
  rw [ey]
  refine lt_of_le_of_lt (V.1.valuation.map_add _ _) (max_lt ?_ ?_)
  · exact PlaceChartPoint.mul_lt V h2 (by rw [map_pow, hx, one_pow])
  · rw [mul_comm]; exact PlaceChartPoint.mul_lt V (PlaceChartPoint.aeval_sub V hA _) (PlaceChartPoint.cle V w)

end K
end PadicSections

end
