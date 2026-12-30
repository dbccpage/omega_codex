import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem value_eq_zero_of_vValAt_zero {k K₁ : Type} [Field k] [Field K₁] [Algebra k K₁]
    (P : HPlace k K₁) (a : k) (h : VValAt P 0 a) : a = 0 := by
  by_contra ha
  unfold VValAt at h
  rw [zero_sub, Valuation.map_neg] at h
  have h1 : P.1.valuation (algebraMap k K₁ a⁻¹) ≤ 1 :=
    (P.1.valuation_le_one_iff _).mpr (P.2.1 _)
  have h2 : P.1.valuation (algebraMap k K₁ a) * P.1.valuation (algebraMap k K₁ a⁻¹) = 1 := by
    rw [← Valuation.map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, Valuation.map_one]
  have h3 : P.1.valuation (algebraMap k K₁ a) * P.1.valuation (algebraMap k K₁ a⁻¹) < 1 :=
    mul_lt_one_of_lt_of_le h h1
  rw [h2] at h3
  exact lt_irrefl _ h3

end G
end PadicSections

end
