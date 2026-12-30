import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Curves.GenusConstantExtension.IntegralIffValuations

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem valuation_le_iff_isIntegral_and_isIntegral_inv {K F : Type} [Field K] [Field F] [Algebra K F] {x : F}
    (hx0 : x ≠ 0) (m : ℕ) (z : F) :
    (∀ V : HPlace K F, (V.1.valuation x ≤ 1 → V.1.valuation z ≤ 1) ∧
        (1 ≤ V.1.valuation x → V.1.valuation z ≤ V.1.valuation x ^ m)) ↔
      IsIntegral (Algebra.adjoin K ({x} : Set F)) z ∧
        IsIntegral (Algebra.adjoin K ({x⁻¹} : Set F)) (z * x⁻¹ ^ m) := by
  rw [isIntegral_adjoin_iff_forall_valuationSubring₂, isIntegral_adjoin_iff_forall_valuationSubring₂]
  have key : ∀ V : ValuationSubring F, V.valuation z ≤ V.valuation x ^ m ↔
      z * x⁻¹ ^ m ∈ V := by
    intro V
    have hc : 0 < V.valuation x ^ m := by
      apply pow_pos; exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0)
    rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_pow, map_inv₀, inv_pow,
      ← div_eq_mul_inv, div_le_one₀ hc]
  have hinv : ∀ V : ValuationSubring F, x⁻¹ ∈ V ↔ 1 ≤ V.valuation x := by
    intro V
    have hv : 0 < V.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0)
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, inv_le_one₀ hv]
  constructor
  · intro H
    refine ⟨fun V hK hxV => ?_, fun V hK hxV => ?_⟩
    · by_cases hVt : V = ⊤
      · rw [hVt]; exact ValuationSubring.mem_top _
      · exact (ValuationSubring.valuation_le_one_iff V z).1
          ((H ⟨V, hK, hVt⟩).1 ((ValuationSubring.valuation_le_one_iff V x).2 hxV))
    · by_cases hVt : V = ⊤
      · rw [hVt]; exact ValuationSubring.mem_top _
      · exact (key V).1 ((H ⟨V, hK, hVt⟩).2 ((hinv V).1 hxV))
  · rintro ⟨H1, H2⟩ V
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact (ValuationSubring.valuation_le_one_iff V.1 z).2
        (H1 V.1 V.2.1 ((ValuationSubring.valuation_le_one_iff V.1 x).1 h))
    · exact (key V.1).2 (H2 V.1 V.2.1 ((hinv V.1).2 h))

end G
end PadicSections
