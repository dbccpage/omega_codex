import Mathlib

namespace PadicSections
namespace G

open Polynomial

open Classical in
theorem card_roots_toFinset_eq_natDegree_of_separable {K : Type} [Field K] [IsAlgClosed K] {f : K[X]} (hf : f.Separable) :
    f.roots.toFinset.card = f.natDegree := by
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hf), IsAlgClosed.card_roots_eq_natDegree]

open Classical in
theorem mem_roots_toFinset_iff_eval_eq_zero {K : Type} [Field K] {f : K[X]} (hf : f ≠ 0) (z : K) :
    z ∈ f.roots.toFinset ↔ f.eval z = 0 := by
  rw [Multiset.mem_toFinset, mem_roots hf, IsRoot.def]

theorem separable_artinSchreier_poly {K : Type} [Field K] (p : ℕ) [CharP K p] (w : K) :
    (X ^ p - X - C w : K[X]).Separable := by
  rw [separable_def]
  have hd : derivative (X ^ p - X - C w : K[X]) = -1 := by
    simp [derivative_X_pow, CharP.cast_eq_zero]
  rw [hd]
  exact isCoprime_one_right.neg_right

theorem natDegree_artinSchreier_poly {K : Type} [Field K] (p : ℕ) (hp : p.Prime) (w : K) :
    (X ^ p - X - C w : K[X]).natDegree = p := by
  rw [natDegree_sub_C, FiniteField.X_pow_card_sub_X_natDegree_eq K hp.one_lt]

theorem mul_geom_sum_succ_add_one (N m : ℕ) : N * ∑ i ∈ Finset.range m, (N + 1) ^ i + 1 = (N + 1) ^ m := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ, ← ih]; ring

theorem pow_prime_pow_eq_add_sum_of_artinSchreier {K : Type} [CommRing K] (p : ℕ) [Fact p.Prime] [CharP K p] (y w : K)
    (hy : y ^ p = y + w) (k : ℕ) :
    y ^ (p ^ k) = y + ∑ j ∈ Finset.range k, w ^ (p ^ j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, add_pow_char, hy, sum_pow_char, Finset.sum_range_succ']
    simp only [pow_zero, pow_one, ← pow_mul, ← pow_succ]
    ring

end G
end PadicSections
