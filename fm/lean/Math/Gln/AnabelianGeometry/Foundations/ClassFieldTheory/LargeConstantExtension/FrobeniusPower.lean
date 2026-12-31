import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PPartDescent.DegreeOnePlace
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.AlgebraicClosure
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.PlaceRestriction
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.LargeConstantExtension.SeparableStatements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem valuation_eq_one_of_pow_eq_self₃ {L : Type} [Field L] (w : ValuationSubring L) (Q : ℕ) (hQ : 2 ≤ Q) (e : L)
    (he : e ^ Q = e) (h0 : e ≠ 0) : w.valuation e = 1 := by
  set x := w.valuation e with hx
  have hx0 : x ≠ 0 := by rw [hx]; exact (Valuation.ne_zero_iff _).2 h0
  have hxQ : x ^ Q = x := by rw [hx, ← map_pow, he]
  have h1 : x ^ (Q - 1) = 1 := by
    have : x ^ (Q - 1) * x = 1 * x := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hxQ, one_mul]
    exact mul_right_cancel₀ hx0 this
  have hQ1 : Q - 1 ≠ 0 := by omega
  rcases lt_trichotomy x 1 with h | h | h
  · exact absurd h1 (pow_lt_one₀ zero_le' h hQ1).ne
  · exact h
  · exact absurd h1 (one_lt_pow₀ h hQ1).ne'

theorem mem_valuationSubring_of_pow_eq_self₅ {L : Type} [Field L] (w : ValuationSubring L) (Q : ℕ) (hQ : 2 ≤ Q) (c : L)
    (hc : c ^ Q = c) : c ∈ w := by
  by_cases h0 : c = 0
  · rw [h0]; exact w.zero_mem
  · exact (w.valuation_le_one_iff c).1 (valuation_eq_one_of_pow_eq_self₃ w Q hQ c hc h0).le

end FunctionFieldLFunctionRoots
end G
end PadicSections
