import Mathlib

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Finset MvPolynomial

theorem aeval_psum_eq_multiset_sum_pow (s : Multiset ℂ) (n : ℕ) :
    aeval (fun x : s => (x : ℂ)) (psum s ℤ n) = (s.map (· ^ n)).sum := by
  classical
  rw [psum, map_sum]
  simp only [map_pow, aeval_X]
  rw [Finset.sum_eq_multiset_sum]
  have := Multiset.map_univ_comp_coe s (fun x : ℂ => x ^ n)
  simpa [Function.comp_def] using congrArg Multiset.sum this

theorem aeval_esymm_eq_multiset_esymm₂ (s : Multiset ℂ) (n : ℕ) :
    aeval (fun x : s => (x : ℂ)) (esymm s ℤ n) = s.esymm n := by
  rw [aeval_esymm_eq_multiset_esymm, Multiset.map_univ_coe]

theorem multiset_newton_identity (s : Multiset ℂ) (k : ℕ) (h : 0 < k) :
    (s.map (· ^ k)).sum = (-1) ^ (k + 1) * k * s.esymm k -
      ∑ a ∈ antidiagonal k with a.1 ∈ Set.Ioo 0 k,
        (-1) ^ a.1 * s.esymm a.1 * (s.map (· ^ a.2)).sum := by
  classical
  have e := congrArg (aeval (fun x : s => (x : ℂ))) (psum_eq_mul_esymm_sub_sum s ℤ k h)
  simp only [map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast,
    aeval_psum_eq_multiset_sum_pow, aeval_esymm_eq_multiset_esymm₂] at e
  convert e using 3

end GreenBrauerCharacters
end G
end PadicSections
