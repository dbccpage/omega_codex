import Mathlib

noncomputable section

namespace PadicSections
namespace K

open Polynomial

def cyclicChainPolynomial (q : ℕ) {k : Type} [Field k] (a : ℕ → k) : ℕ → k[X]
  | 0 => C (a 0) * X ^ q
  | (i+1) => (cyclicChainPolynomial q a i) ^ q + C (a (i+1)) * X ^ q

theorem eval_cyclicChainPolynomial_zero (q : ℕ) {k : Type} [Field k] (a : ℕ → k) (x : k) :
    (cyclicChainPolynomial q a 0).eval x = a 0 * x ^ q := by simp [cyclicChainPolynomial]

theorem eval_succ (q : ℕ) {k : Type} [Field k] (a : ℕ → k) (i : ℕ) (x : k) :
    (cyclicChainPolynomial q a (i+1)).eval x = ((cyclicChainPolynomial q a i).eval x) ^ q + a (i+1) * x ^ q := by
  simp [cyclicChainPolynomial]

theorem derivative_cyclicChainPolynomial (q : ℕ) {k : Type} [Field k] [CharP k q] (a : ℕ → k) (i : ℕ) :
    derivative (cyclicChainPolynomial q a i) = 0 := by
  induction i with
  | zero => simp [cyclicChainPolynomial, derivative_X_pow, CharP.cast_eq_zero]
  | succ i ih => simp [cyclicChainPolynomial, derivative_pow, CharP.cast_eq_zero, ih]

theorem natDegree_cyclicChainPolynomial (q : ℕ) {k : Type} [Field k] (hq : 2 ≤ q) (a : ℕ → k)
    (ha : a 0 ≠ 0) (i : ℕ) : (cyclicChainPolynomial q a i).natDegree = q ^ (i+1) := by
  induction i with
  | zero => simp [cyclicChainPolynomial, natDegree_C_mul_X_pow q (a 0) ha]
  | succ i ih =>
    have h1 : ((cyclicChainPolynomial q a i) ^ q).natDegree = q ^ (i+2) := by
      rw [natDegree_pow, ih]; ring
    have h2 : (C (a (i+1)) * X ^ q).natDegree ≤ q := natDegree_C_mul_X_pow_le _ _
    have h3 : q < q ^ (i+2) := by
      calc q = q ^ 1 := (pow_one q).symm
        _ < q ^ (i+2) := Nat.pow_lt_pow_right (by omega) (by omega)
    show ((cyclicChainPolynomial q a i) ^ q + C (a (i+1)) * X ^ q).natDegree = q ^ (i+1+1)
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega), h1]

theorem exists_ne_zero_eval_cyclicChainPolynomial_eq (q : ℕ) {k : Type} [Field k] [IsAlgClosed k] [CharP k q] (hq : q.Prime)
    (a : ℕ → k) (ha : a 0 ≠ 0) (m : ℕ) :
    ∃ x : k, x ≠ 0 ∧ (cyclicChainPolynomial q a m).eval x = x := by
  classical
  set P := cyclicChainPolynomial q a m - X with hP
  have hq2 : 2 ≤ q := hq.two_le
  have hlt : 1 < q ^ (m+1) := Nat.one_lt_pow (by omega) (by omega)
  have hdeg : P.natDegree = q ^ (m+1) := by
    rw [hP, natDegree_sub_eq_left_of_natDegree_lt
      (by rw [natDegree_X, natDegree_cyclicChainPolynomial q hq2 a ha m]; exact hlt),
      natDegree_cyclicChainPolynomial q hq2 a ha m]
  have hsep : P.Separable := by
    rw [separable_def]
    have : derivative P = -1 := by simp [hP, derivative_cyclicChainPolynomial]
    rw [this]; exact isCoprime_one_right.neg_right
  have hnd := nodup_roots hsep
  have hcard : P.roots.card = q ^ (m+1) := by rw [IsAlgClosed.card_roots_eq_natDegree, hdeg]
  have hfc : P.roots.toFinset.card = q ^ (m+1) := by
    rw [Multiset.toFinset_card_of_nodup hnd, hcard]
  obtain ⟨x, hx, hx0⟩ := Finset.exists_mem_ne (by rw [hfc]; exact hlt) (0 : k)
  have hP0 : P ≠ 0 := by intro h; rw [h, natDegree_zero] at hdeg; omega
  refine ⟨x, hx0, ?_⟩
  rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot, hP, eval_sub, eval_X, sub_eq_zero] at hx
  exact hx

end K
end PadicSections
