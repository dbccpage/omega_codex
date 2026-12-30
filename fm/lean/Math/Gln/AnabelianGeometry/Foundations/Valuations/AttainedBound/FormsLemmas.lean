import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.FormsStatements
import Gln.AnabelianGeometry.Foundations.FieldTheory.MonogenicModel.Transcendence

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem pow_mem_valuationSubring_iff {k : Type} [Field k] (O : ValuationSubring k) (a : k) {m : ℕ}
    (hm : m ≠ 0) : a ^ m ∈ O ↔ a ∈ O := by
  rw [← O.valuation_le_one_iff, ← O.valuation_le_one_iff, map_pow]
  exact pow_le_one_iff hm

theorem grdNineAFormsG_poly {k L : Type} [Field k] [Field L] [Algebra k L] (z : L) (D : ℕ)
    (a : ℕ → k) : (∑ n ∈ Finset.range D, algebraMap k L (a n) * z ^ n) =
      aeval z (∑ n ∈ Finset.range D, C (a n) * X ^ n) ∧
      ∀ n, (∑ m ∈ Finset.range D, C (a m) * X ^ m).coeff n = if n < D then a n else 0 := by
  refine ⟨by simp [map_sum], fun n => ?_⟩
  rw [finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

end G
end PadicSections
