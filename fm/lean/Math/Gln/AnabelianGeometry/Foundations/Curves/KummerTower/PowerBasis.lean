import Mathlib

namespace PadicSections
namespace G

open Polynomial in
theorem powers_span_and_linearIndependent {K L : Type*} [Field K] [Field L] [Algebra K L] (x : L) (N : ℕ)
    (hg : Algebra.adjoin K {x} = ⊤) (hN : Module.finrank K L = N) (hN0 : 0 < N) :
    (∀ w : L, ∃ u : ℕ → K, w = ∑ m ∈ Finset.range N, algebraMap K L (u m) * x ^ m) ∧
    (∀ u : ℕ → K, ∑ m ∈ Finset.range N, algebraMap K L (u m) * x ^ m = 0 →
      ∀ j < N, u j = 0) := by
  classical
  have hfin : FiniteDimensional K L := Module.finite_of_finrank_pos (hN ▸ hN0)
  have hint : IsIntegral K x := IsIntegral.of_finite K x
  have hle : Algebra.adjoin K {x} ≤ (IntermediateField.adjoin K {x}).toSubalgebra :=
    IntermediateField.algebra_adjoin_le_adjoin K {x}
  have htop : IntermediateField.adjoin K {x} = ⊤ := by
    rw [eq_top_iff]; intro z _
    have : z ∈ Algebra.adjoin K {x} := by rw [hg]; exact Algebra.mem_top
    exact hle this
  have hdeg : (minpoly K x).natDegree = N := by
    rw [← hN, ← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank hint]
  have hmon := minpoly.monic hint
  have hm0 := minpoly.ne_zero hint
  have hdegd : (minpoly K x).degree = N := by rw [degree_eq_natDegree hm0, hdeg]
  refine ⟨fun w => ?_, fun u hu j hj => ?_⟩
  · have hw : w ∈ Algebra.adjoin K {x} := by rw [hg]; exact Algebra.mem_top
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hw
    obtain ⟨P, rfl⟩ := hw
    set R := P %ₘ minpoly K x with hRdef
    have hR : aeval x R = aeval x P :=
      aeval_modByMonic_eq_self_of_root (minpoly.aeval K x)
    have hRd : R.degree < N := by rw [← hdegd]; exact degree_modByMonic_lt P hmon
    have hRn : R.natDegree < N := by
      by_cases h0 : R = 0
      · rw [h0, natDegree_zero]; exact hN0
      · exact (natDegree_lt_iff_degree_lt h0).2 hRd
    refine ⟨R.coeff, ?_⟩
    change (aeval x) P = _
    rw [← hR, aeval_eq_sum_range' hRn]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Algebra.smul_def]
  · set P : K[X] := ∑ m ∈ Finset.range N, C (u m) * X ^ m with hP
    have hcoeff : ∀ i, P.coeff i = if i < N then u i else 0 := by
      intro i
      rw [hP, finsetSum_coeff]
      simp only [coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]
      simp [Finset.mem_range]
    have hev : aeval x P = 0 := by
      rw [hP, map_sum]
      simpa [aeval_C, aeval_X_pow] using hu
    have hPd : P.degree < N := by
      rw [degree_lt_iff_coeff_zero]
      intro m hm
      rw [hcoeff]; simp; omega
    have hP0 : P = 0 := by
      by_contra hne
      have := minpoly.degree_le_of_ne_zero K x hne hev
      rw [hdegd] at this
      exact absurd (lt_of_le_of_lt this hPd) (lt_irrefl _)
    have := hcoeff j
    rw [hP0, coeff_zero, if_pos hj] at this
    exact this.symm

end G
end PadicSections
