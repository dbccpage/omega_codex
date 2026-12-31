import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.SectionClasses.PointOnCurve

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

variable {Om F : Type u} [Field Om] [Field F] [Algebra Om F]

theorem valuation_const_eq_one₂ (V : B.HPlace Om F) (c : Om) (hc : c ≠ 0) :
    V.1.valuation (algebraMap Om F c) = 1 := by
  have h1 : V.1.valuation (algebraMap Om F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  refine le_antisymm h1 ?_
  by_contra hlt
  push Not at hlt
  exact hc (S4Nrm1_cst V c hlt)

theorem valuation_mul_sub_const_mul_lt_one₂ (V : B.HPlace Om F) (z₁ z₂ : F) (c₁ c₂ : Om)
    (h₁ : V.1.valuation (z₁ - algebraMap Om F c₁) < 1)
    (h₂ : V.1.valuation (z₂ - algebraMap Om F c₂) < 1) :
    V.1.valuation (z₁ * z₂ - algebraMap Om F (c₁ * c₂)) < 1 := by
  have e : z₁ * z₂ - algebraMap Om F (c₁ * c₂) =
      z₁ * (z₂ - algebraMap Om F c₂) + (z₁ - algebraMap Om F c₁) * algebraMap Om F c₂ := by
    rw [map_mul]; ring
  rw [e]
  have hz := S4Nrm1_le1 V z₁ c₁ h₁
  have hc : V.1.valuation (algebraMap Om F c₂) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hz) h₂
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hc) h₁

theorem valuation_inv_sub_const_inv_lt_one (V : B.HPlace Om F) (z : F) (c : Om) (hc : c ≠ 0)
    (h : V.1.valuation (z - algebraMap Om F c) < 1) :
    V.1.valuation (z⁻¹ - algebraMap Om F c⁻¹) < 1 := by
  have h1 := valuation_const_eq_one₂ V c hc
  have hz : V.1.valuation z = 1 := by
    rw [← h1]; exact Valuation.map_eq_of_sub_lt _ (by rw [h1]; exact h)
  have hz0 : z ≠ 0 := by
    intro h0; rw [h0, map_zero] at hz; exact zero_ne_one hz
  have hc0 : algebraMap Om F c ≠ 0 := (_root_.map_ne_zero _).2 hc
  have e : z⁻¹ - algebraMap Om F c⁻¹ =
      (algebraMap Om F c - z) * (z⁻¹ * (algebraMap Om F c)⁻¹) := by
    rw [map_inv₀]; field_simp
  rw [e, map_mul, map_mul, map_inv₀, map_inv₀, hz, h1, inv_one, mul_one, mul_one,
    Valuation.map_sub_swap]
  exact h

theorem secondChart_of_firstChart {f : Om[X]} (C : KCurve Om F f) (g : ℕ) (V : B.HPlace Om F) (a b : Om)
    (h : C.IsFirstChartPoint V a b) (ha : a ≠ 0) : C.IsSecondChartPoint g V a⁻¹ (b / a ^ (g + 1)) := by
  have hi := valuation_inv_sub_const_inv_lt_one V C.x a ha h.1
  refine ⟨hi, ?_⟩
  have hp := S4Nrm1_poly V C.x⁻¹ a⁻¹ hi (X ^ (g + 1))
  simp only [aeval_X_pow, eval_pow, eval_X] at hp
  have hm := valuation_mul_sub_const_mul_lt_one₂ V C.y (C.x⁻¹ ^ (g + 1)) b (a⁻¹ ^ (g + 1)) h.2 hp
  have e1 : C.y / C.x ^ (g + 1) = C.y * C.x⁻¹ ^ (g + 1) := by rw [div_eq_mul_inv, inv_pow]
  have e2 : b / a ^ (g + 1) = b * a⁻¹ ^ (g + 1) := by rw [div_eq_mul_inv, inv_pow]
  rw [e1, e2]; exact hm

theorem firstChart_of_secondChart {f : Om[X]} (C : KCurve Om F f) (g : ℕ) (V : B.HPlace Om F) (u w : Om)
    (h : C.IsSecondChartPoint g V u w) (hu : u ≠ 0) : C.IsFirstChartPoint V u⁻¹ (w / u ^ (g + 1)) := by
  have hi := valuation_inv_sub_const_inv_lt_one V C.x⁻¹ u hu h.1
  rw [inv_inv] at hi
  refine ⟨hi, ?_⟩
  have hp := S4Nrm1_poly V C.x u⁻¹ hi (X ^ (g + 1))
  simp only [aeval_X_pow, eval_pow, eval_X] at hp
  have hm := valuation_mul_sub_const_mul_lt_one₂ V (C.y / C.x ^ (g + 1)) (C.x ^ (g + 1)) w (u⁻¹ ^ (g + 1)) h.2 hp
  have hx := hyperelliptic_x_ne_zero C
  have e1 : C.y / C.x ^ (g + 1) * C.x ^ (g + 1) = C.y := div_mul_cancel₀ _ (pow_ne_zero _ hx)
  have e2 : w * u⁻¹ ^ (g + 1) = w / u ^ (g + 1) := by rw [div_eq_mul_inv, inv_pow]
  rw [e1, e2] at hm; exact hm

theorem valuationSubring_mem_of_sq_mem (O : ValuationSubring Om) (b : Om) (h : b ^ 2 ∈ O) : b ∈ O := by
  rcases O.mem_or_inv_mem b with hb | hb
  · exact hb
  · by_cases h0 : b = 0
    · rw [h0]; exact O.zero_mem
    · have e : b = b ^ 2 * b⁻¹ := by rw [pow_two, mul_assoc, mul_inv_cancel₀ h0, mul_one]
      rw [e]; exact O.mul_mem _ _ h hb

end K
end PadicSections

end
