import Mathlib

namespace PadicSections
namespace G

open Polynomial

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem exists_sum_pow_of_mem_adjoin_radical (F : IntermediateField E A) {t z : A} (ht : t ∈ F) {N : ℕ} (hN : 1 ≤ N)
    (hz : z ^ N = t) {x : A} (hx : x ∈ IntermediateField.adjoin F {z}) :
    ∃ a : ℕ → A, (∀ i, a i ∈ F) ∧ x = ∑ i ∈ Finset.range N, a i * z ^ i := by
  set q : F[X] := X ^ N - C (⟨t, ht⟩ : F) with hq
  have hmon : q.Monic := monic_X_pow_sub_C _ (by omega)
  have hdeg : q.natDegree = N := natDegree_X_pow_sub_C
  have hq1 : q ≠ 1 := by
    intro h; rw [h, natDegree_one] at hdeg; omega
  have hroot : aeval z q = 0 := by
    simp [hq, hz]
  have halg : IsAlgebraic F z := ⟨q, hmon.ne_zero, hroot⟩
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg,
    Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨f, rfl⟩ := hx
  refine ⟨fun i => ((f %ₘ q).coeff i : A), fun i => (f %ₘ q).coeff i |>.2, ?_⟩
  change aeval z f = _
  rw [← aeval_modByMonic_eq_self_of_root hroot,
    aeval_eq_sum_range' (hdeg ▸ natDegree_modByMonic_lt f hmon hq1)]
  simp [Algebra.smul_def]

end G
end PadicSections
