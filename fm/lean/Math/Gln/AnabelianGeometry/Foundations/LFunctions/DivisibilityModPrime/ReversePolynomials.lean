import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.DivisibilityModPrime.Defs

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial

private lemma reverse_reverse_of_coeff_zero_ne_zero {F : Type} [Field F] (A : F[X]) (h : A.coeff 0 ≠ 0) :
    A.reverse.reverse = A := by
  have ht : A.natTrailingDegree = 0 := natTrailingDegree_eq_zero.2 (Or.inr h)
  have hd : A.reverse.natDegree = A.natDegree := by rw [reverse_natDegree, ht, Nat.sub_zero]
  rw [show A.reverse.reverse = reflect A.reverse.natDegree A.reverse from rfl, hd]
  exact reflect_reflect

private lemma reverse_pow_of_field {F : Type} [Field F] (P : F[X]) (d : ℕ) :
    (P ^ d).reverse = P.reverse ^ d := by
  induction d with
  | zero => simpa using reverse_C (1 : F)
  | succ n ih => rw [pow_succ, reverse_mul_of_domain, ih, pow_succ]

private lemma reverse_X_pow_sub_C {F : Type} [Field F] (c : F) (N : ℕ) (_hN : 1 ≤ N) :
    (X ^ N - Polynomial.C c).reverse = 1 - Polynomial.C c * X ^ N := by
  have hdeg : (X ^ N - Polynomial.C c : F[X]).natDegree = N := natDegree_X_pow_sub_C
  unfold reverse
  rw [hdeg, reflect_sub, reflect_monomial, reflect_C, revAt_le (le_refl N), Nat.sub_self, pow_zero]

theorem rev_holds : ReversePolynomialDivisibility := by
  intro F _ A C q N d hN hA hC hdiv
  obtain ⟨u, hu⟩ := hdiv
  have hA0 : A.coeff 0 ≠ 0 := by rw [hA]; exact one_ne_zero
  have hC0 : C.coeff 0 ≠ 0 := by rw [hC]; exact one_ne_zero
  have h1 : (X ^ N - 1 : F[X]) = X ^ N - Polynomial.C 1 := by rw [map_one]
  have key : (X * (C.reverse * (X ^ N - Polynomial.C q ^ N)) * (X ^ N - 1)).reverse =
      C * (1 - X ^ N) * (1 - (Polynomial.C q * X) ^ N) := by
    rw [reverse_mul_of_domain, reverse_X_mul, reverse_mul_of_domain, reverse_reverse_of_coeff_zero_ne_zero C hC0,
      ← map_pow, reverse_X_pow_sub_C _ N hN, h1, reverse_X_pow_sub_C _ N hN, map_one, one_mul, mul_pow, map_pow]
    ring
  refine ⟨u.reverse, ?_⟩
  have := congrArg Polynomial.reverse hu
  rw [reverse_pow_of_field, key, reverse_mul_of_domain, reverse_reverse_of_coeff_zero_ne_zero A hA0] at this
  exact this

end LFunctionModPrime
end G
end PadicSections
