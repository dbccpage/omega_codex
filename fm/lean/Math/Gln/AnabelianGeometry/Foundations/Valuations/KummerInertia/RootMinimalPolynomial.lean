import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.KummerInertia.RootExpansion

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {L A : Type} [Field L] [Field A] [Algebra L A]

theorem minpoly_root_localParameter {O : ValuationSubring A} {t0 : L} (h : isParameterForValuationSubring O t0)
    {l c : ℕ} (hl : l.Prime) {y : A} (hy : y ^ (l ^ c) = algebraMap L A t0) :
    minpoly L y = X ^ (l ^ c) - C t0 := by
  have hn : l ^ c ≠ 0 := pow_ne_zero _ hl.ne_zero
  have hmon : (X ^ (l ^ c) - C t0 : L[X]).Monic := monic_X_pow_sub_C t0 hn
  have hroot : aeval y (X ^ (l ^ c) - C t0 : L[X]) = 0 := by simp [hy]
  have hint : IsIntegral L y := ⟨_, hmon, hroot⟩
  have hdvd := minpoly.dvd L y hroot
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmon hdvd ?_).symm
  rw [natDegree_X_pow_sub_C]
  by_contra hlt
  push Not at hlt
  set P := minpoly L y with hP
  have h0 : aeval y P = 0 := minpoly.aeval L y
  rw [aeval_eq_sum_range' hlt] at h0
  simp only [Algebra.smul_def] at h0
  obtain ⟨j, -, hj, hmax⟩ := exists_dominant_term_root_expansion h hl hy P.coeff
  have hd := hmax P.natDegree hlt
  have hc : P.coeff P.natDegree = 1 := (minpoly.monic hint).leadingCoeff
  rw [hc, map_one, one_mul, ← hj, h0, map_zero] at hd
  have hy0 : y ≠ 0 := root_localParameter_ne_zero h hy
  have hyd : y ^ P.natDegree ≠ 0 := pow_ne_zero _ hy0
  exact ((Valuation.ne_zero_iff O.valuation).2 hyd) (le_antisymm hd zero_le)

theorem valuation_sum_rootPow_eq_of_coeff {O : ValuationSubring A} {t0 : L} (h : isParameterForValuationSubring O t0)
    {l c : ℕ} (hl : l.Prime) {y : A} (hy : y ^ (l ^ c) = algebraMap L A t0) (a a' : ℕ → L)
    (ht : ∀ i, O.valuation (algebraMap L A (a' i) * y ^ i) = O.valuation (algebraMap L A (a i) * y ^ i)) :
    O.valuation (∑ i ∈ Finset.range (l ^ c), algebraMap L A (a' i) * y ^ i) =
      O.valuation (∑ i ∈ Finset.range (l ^ c), algebraMap L A (a i) * y ^ i) := by
  obtain ⟨j, hj, hjv, hjm⟩ := exists_dominant_term_root_expansion h hl hy a
  obtain ⟨j', hj', hjv', hjm'⟩ := exists_dominant_term_root_expansion h hl hy a'
  rw [hjv, hjv']
  apply le_antisymm
  · rw [ht]; exact hjm j' hj'
  · rw [← ht]; exact hjm' j hj

theorem valuation_aut_eq_on_adjoin_root {O : ValuationSubring A} {t0 : L} (h : isParameterForValuationSubring O t0)
    {l c : ℕ} (hl : l.Prime) {y : A} (hy : y ^ (l ^ c) = algebraMap L A t0) {ζ : L}
    (hz : O.valuation (algebraMap L A ζ) = 1) (σ : A ≃ₐ[L] A)
    (hσ : σ y = algebraMap L A ζ * y) :
    ∀ x ∈ IntermediateField.adjoin L {y}, O.valuation (σ x) = O.valuation x := by
  intro x hx
  have hn : l ^ c ≠ 0 := pow_ne_zero _ hl.ne_zero
  have hmon : (X ^ (l ^ c) - C t0 : L[X]).Monic := monic_X_pow_sub_C t0 hn
  have hroot : aeval y (X ^ (l ^ c) - C t0 : L[X]) = 0 := by simp [hy]
  have hint : IsIntegral L y := ⟨_, hmon, hroot⟩
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p, rfl⟩ := hx
  have hq1 : (X ^ (l ^ c) - C t0 : L[X]) ≠ 1 := by
    intro h1
    have := congrArg natDegree h1
    rw [natDegree_X_pow_sub_C, natDegree_one] at this
    exact hn this
  set r := p %ₘ (X ^ (l ^ c) - C t0 : L[X]) with hr
  have hrd : r.natDegree < l ^ c := by
    have := natDegree_modByMonic_lt p hmon hq1
    rwa [natDegree_X_pow_sub_C] at this
  have hx' : aeval y p = aeval y r := (aeval_modByMonic_eq_self_of_root hroot).symm
  change O.valuation (σ (aeval y p)) = O.valuation (aeval y p)
  rw [hx', ← aeval_algHom_apply, hσ, aeval_eq_sum_range' hrd, aeval_eq_sum_range' hrd]
  simp only [Algebra.smul_def]
  have e1 : ∀ i, algebraMap L A (r.coeff i) * (algebraMap L A ζ * y) ^ i =
      algebraMap L A (r.coeff i * ζ ^ i) * y ^ i := by
    intro i; rw [mul_pow, map_mul, map_pow]; ring
  simp only [e1]
  apply valuation_sum_rootPow_eq_of_coeff h hl hy
  intro i
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, hz, one_pow, mul_one, map_mul]

end G
end PadicSections

end
