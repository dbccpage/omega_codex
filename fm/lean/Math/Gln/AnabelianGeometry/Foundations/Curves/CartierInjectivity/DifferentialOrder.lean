import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.UnitConditionGeometric
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannHurwitz.Orders

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

theorem exists_differential_coeff_of_valuation_eq_pow {k E : Type} [Field k] [IsAlgClosed k] [CharP k 2] [Field E] [Algebra k E]
    (hE : IsFunField k E) (W : HPlace k E) (s : E) (hs : IsUnif W s) (T : E) (n : ℕ)
    (hT : W.1.valuation T = W.1.valuation s ^ n) :
    ∃ u : E, dd (k := k) T = u • dd (k := k) s ∧ W.1.valuation u ≤ W.1.valuation s ^ (n - 1) := by
  have hs0 : s ≠ 0 := PadicSections.V.ne_zero_of_isUnif₁₄ hs
  have hvs : W.1.valuation s ≤ 1 := le_of_lt hs.1
  set ε : E := T / s ^ n with hεdef
  have hε1 : W.1.valuation ε ≤ 1 := by
    rw [hεdef, map_div₀, map_pow, hT, div_self (pow_ne_zero _ (by simpa using hs0))]
  obtain ⟨ε', hε', hv'⟩ := PadicSections.Y.derivIntegralOfIntegral_holds 2 k E Nat.prime_two hE W s hs ε hε1
  have hTe : T = ε * s ^ n := by rw [hεdef]; field_simp
  refine ⟨ε * ((n : E) * s ^ (n - 1)) + s ^ n * ε', ?_, ?_⟩
  · rw [hTe]
    show KaehlerDifferential.D k E (ε * s ^ n) = _
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    rw [show KaehlerDifferential.D k E ε = dd (k := k) ε from rfl, hε']
    rw [← Nat.cast_smul_eq_nsmul E, smul_smul, smul_smul, smul_smul, add_smul]
    rw [mul_assoc]
  · have hn1 : W.1.valuation (n : E) ≤ 1 := by
      have : (n : E) = algebraMap k E (n : k) := by simp
      rw [this, ValuationSubring.valuation_le_one_iff]; exact W.2.1 _
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [map_mul, map_mul, map_pow]
      calc W.1.valuation ε * (W.1.valuation (n : E) * W.1.valuation s ^ (n - 1))
          ≤ 1 * (1 * W.1.valuation s ^ (n - 1)) := by gcongr
        _ = _ := by simp
    · rw [map_mul, map_pow]
      calc W.1.valuation s ^ n * W.1.valuation ε' ≤ W.1.valuation s ^ (n - 1) * 1 := by
            exact mul_le_mul' (pow_le_pow_of_le_one (by simp) hvs (Nat.sub_le n 1)) hv'
        _ = _ := mul_one _

end G
end PadicSections
