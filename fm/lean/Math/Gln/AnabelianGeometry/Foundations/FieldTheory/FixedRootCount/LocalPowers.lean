import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedRootCount.BivariateReadings

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem valuation_pow_sub_pow_lt_one₁₂ {E : Type} [Field E] (W : ValuationSubring E) (a c : E) (ha : a ∈ W)
    (hc : c ∈ W) (h : W.valuation (a - c) < 1) (i : ℕ) : W.valuation (a ^ i - c ^ i) < 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e : a ^ (i + 1) - c ^ (i + 1) = a * (a ^ i - c ^ i) + c ^ i * (a - c) := by ring
    rw [e]
    apply Valuation.map_add_lt _
    · rw [Valuation.map_mul]
      calc W.valuation a * W.valuation (a ^ i - c ^ i) ≤ 1 * W.valuation (a ^ i - c ^ i) :=
            by gcongr; exact ((W.valuation_le_one_iff a).2 ha)
        _ < 1 := by rw [one_mul]; exact ih
    · rw [Valuation.map_mul]
      calc W.valuation (c ^ i) * W.valuation (a - c) ≤ 1 * W.valuation (a - c) :=
            by gcongr; exact ((W.valuation_le_one_iff _).2 (W.pow_mem hc i))
        _ < 1 := by rw [one_mul]; exact h

end G
end PadicSections

end
