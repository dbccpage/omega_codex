import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.Statements
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.ValueFiniteness
import Gln.AnabelianGeometry.Foundations.FieldTheory.MonogenicModel.Transcendence

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem grdDataExFund_polyMem {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]
    (O : ValuationSubring k₁) (z : L) (W : ValuationSubring L) (hW : GrdGauss O z W)
    (Q : k₁[X]) (hQ : ∀ n, Q.coeff n ∈ O) : aeval z Q ∈ W := by
  have hz : z ∈ W := by
    have h1 := hW.2 X (fun n => by rw [coeff_X]; split_ifs <;> simp) ⟨1, by simp⟩
    rw [aeval_X] at h1
    exact (W.valuation_le_one_iff z).1 (le_of_eq h1)
  rw [aeval_eq_sum_range]
  refine W.sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  refine W.mul_mem _ _ ?_ (W.pow_mem hz i)
  have := hQ i
  rw [← hW.1, ValuationSubring.mem_comap] at this
  exact this

theorem grdDataExFund_mulLt {L : Type} [Field L] (W : ValuationSubring L) (a c : L)
    (ha : a ∈ W) (hc : W.valuation c < 1) : W.valuation (a * c) < 1 := by
  rw [map_mul]
  have := (W.valuation_le_one_iff a).2 ha
  calc W.valuation a * W.valuation c ≤ 1 * W.valuation c := by gcongr
    _ = W.valuation c := one_mul _
    _ < 1 := hc

end G
end PadicSections
