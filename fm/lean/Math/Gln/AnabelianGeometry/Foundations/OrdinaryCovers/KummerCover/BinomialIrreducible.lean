import Mathlib

universe u

open Polynomial IntermediateField

namespace PadicSections
namespace Z

theorem irreducible_X_pow_sub_C_of_sq_eq_neg_one {K : Type u} [Field K] {n : ℕ} (hn : n ≠ 0) {a : K}
    (hi : ∃ i : K, i ^ 2 = -1)
    (ha : ∀ p : ℕ, p.Prime → p ∣ n → ∀ b : K, b ^ p ≠ a) :
    Irreducible (X ^ n - C a) := by
  induction n using induction_on_primes generalizing K a with
  | zero => exact absurd rfl hn
  | one => simpa using irreducible_X_sub_C a
  | prime_mul p n hp IH =>
    rw [mul_comm]
    apply X_pow_mul_sub_C_irreducible
      (X_pow_sub_C_irreducible_of_prime hp (ha p hp (dvd_mul_right _ _)))
    intro E _ _ x hx
    have hint : IsIntegral K x := not_not.mp fun h ↦ by
      simpa only [degree_zero, degree_X_pow_sub_C hp.pos,
        WithBot.natCast_ne_bot] using congr_arg degree (hx.symm.trans (dif_neg h))
    obtain ⟨i, hi2⟩ := hi
    apply IH (right_ne_zero_of_mul hn)
      ⟨algebraMap K _ i, by rw [← map_pow, hi2, map_neg, map_one]⟩
    intro q hq hqn b hb
    obtain ⟨j, hj⟩ : ∃ j : K, j ^ q = -1 := by
      rcases hq.eq_two_or_odd' with rfl | hodd
      · exact ⟨i, hi2⟩
      · exact ⟨-1, hodd.neg_one_pow⟩
    apply ha q hq (dvd_mul_of_dvd_right hqn p) (j ^ (p + 1) * Algebra.norm K b)
    rw [mul_pow, ← pow_mul, mul_comm (p + 1) q, pow_mul, hj, ← map_pow, hb,
      ← adjoin.powerBasis_gen hint, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
    simp [minpoly_gen, hx, hp.ne_zero.symm]
    ring_nf
    simp

end Z
end PadicSections
