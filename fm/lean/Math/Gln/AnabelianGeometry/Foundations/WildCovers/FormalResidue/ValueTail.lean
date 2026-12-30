import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.FormalResidue.Statements

namespace PadicSections
namespace Y

theorem pow_mem_span_pow_of_le {O : Type*} [CommRing O] {π a : O} (ha : a ∈ Ideal.span {π})
    {M k : ℕ} (hk : M ≤ k) : a ^ k ∈ Ideal.span {π ^ M} := by
  rw [Ideal.mem_span_singleton] at ha ⊢
  exact (pow_dvd_pow_of_dvd ha M).trans (pow_dvd_pow a hk)

theorem eval_mem_span_pow_of_coeff_eq_zero {O : Type*} [CommRing O] {π a : O} (ha : a ∈ Ideal.span {π})
    {M : ℕ} (P : Polynomial O) (hP : ∀ k < M, P.coeff k = 0) :
    P.eval a ∈ Ideal.span {π ^ M} := by
  rw [Polynomial.eval_eq_sum_range]
  refine Ideal.sum_mem _ fun k _ => ?_
  by_cases hk : k < M
  · simp [hP k hk]
  · exact Ideal.mul_mem_left _ _ (pow_mem_span_pow_of_le ha (not_lt.mp hk))

theorem eval_trunc_mem_span_pow_of_coeff_eq_zero {O : Type*} [CommRing O] {π a : O} (ha : a ∈ Ideal.span {π})
    {M : ℕ} (f : PowerSeries O) (hf : ∀ k < M, PowerSeries.coeff k f = 0) (N : ℕ) :
    (PowerSeries.trunc N f).eval a ∈ Ideal.span {π ^ M} := by
  refine eval_mem_span_pow_of_coeff_eq_zero ha _ fun k hk => ?_
  rw [PowerSeries.coeff_trunc]
  split_ifs <;> simp [hf k hk]

end Y
end PadicSections
