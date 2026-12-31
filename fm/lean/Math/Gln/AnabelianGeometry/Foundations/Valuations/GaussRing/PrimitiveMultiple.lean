import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace GaussRingNormalisation

variable {L : Type} [Field L]

theorem normalize (Ot : ValuationSubring L) (P : Polynomial L) (hP : P ≠ 0) :
    ∃ (c : L) (i0 : ℕ), c ≠ 0 ∧ (∀ i, c * P.coeff i ∈ Ot) ∧ c * P.coeff i0 = 1 := by
  have hs : P.support.Nonempty := Polynomial.support_nonempty.mpr hP
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image P.support (fun i => Ot.valuation (P.coeff i)) hs
  have hc0 : P.coeff i0 ≠ 0 := Polynomial.mem_support_iff.mp hi0
  refine ⟨(P.coeff i0)⁻¹, i0, inv_ne_zero hc0, fun i => ?_, inv_mul_cancel₀ hc0⟩
  by_cases hi : i ∈ P.support
  · rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀]
    have hv0 : Ot.valuation (P.coeff i0) ≠ 0 := by
      rw [Ne, Valuation.zero_iff]; exact hc0
    have := hmax i hi
    calc (Ot.valuation (P.coeff i0))⁻¹ * Ot.valuation (P.coeff i)
        ≤ (Ot.valuation (P.coeff i0))⁻¹ * Ot.valuation (P.coeff i0) := by gcongr
      _ = 1 := inv_mul_cancel₀ hv0
  · rw [Polynomial.notMem_support_iff.mp hi, mul_zero]; exact Ot.zero_mem

end GaussRingNormalisation
end G
end PadicSections
