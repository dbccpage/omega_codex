import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverReduction.Statements

namespace PadicSections
namespace G
namespace V

open PadicSections.V

theorem valuationEqTransfer_holds : PadicSections.G.Z.ValuationEqTransfer := by
  intro F F' _ _ _ A B hAB a b hab
  by_cases hb : b = 0
  · subst hb
    have ha : a = 0 := by
      rw [map_zero] at hab
      exact (Valuation.zero_iff _).mp hab
    subst ha
    rfl
  have ha : a ≠ 0 := by
    intro h
    subst h
    rw [map_zero] at hab
    exact hb ((Valuation.zero_iff _).mp hab.symm)
  have hvb : A.valuation b ≠ 0 := (Valuation.ne_zero_iff _).mpr hb
  have hva : A.valuation a ≠ 0 := (Valuation.ne_zero_iff _).mpr ha
  have h1 : a / b ∈ A := by
    rw [← A.valuation_le_one_iff, map_div₀, hab, div_self hvb]
  have h2 : b / a ∈ A := by
    rw [← A.valuation_le_one_iff, map_div₀, hab, div_self hvb]
  have k1 := (B.valuation_le_one_iff _).mpr ((hAB _).mpr h1)
  have k2 := (B.valuation_le_one_iff _).mpr ((hAB _).mpr h2)
  have e1 : a = a / b * b := (div_mul_cancel₀ a hb).symm
  have e2 : b = b / a * a := (div_mul_cancel₀ b ha).symm
  apply le_antisymm
  · conv_lhs => rw [e1]
    rw [map_mul, map_mul]
    exact mul_le_of_le_one_left' k1
  · conv_lhs => rw [e2]
    rw [map_mul, map_mul]
    exact mul_le_of_le_one_left' k2

end V
end G
end PadicSections
