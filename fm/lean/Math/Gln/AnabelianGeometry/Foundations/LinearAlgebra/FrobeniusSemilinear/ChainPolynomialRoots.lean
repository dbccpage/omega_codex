import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearAlgebra.SemilinearFixedVectors.Polynomials

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem derivative_cyclicChainPolynomial_eq_zero (q : ℕ) {k : Type} [Field k] (hq0 : (q : k) = 0) (a : ℕ → k) (i : ℕ) :
    derivative (PadicSections.K.cyclicChainPolynomial q a i) = 0 := by
  induction i with
  | zero => simp [PadicSections.K.cyclicChainPolynomial, derivative_X_pow, hq0]
  | succ i ih => simp [PadicSections.K.cyclicChainPolynomial, derivative_pow, hq0, ih]

theorem exists_ne_zero_eval_cyclicChainPolynomial_eq_self (q : ℕ) {k : Type} [Field k] [IsAlgClosed k] (hq0 : (q : k) = 0)
    (hq2 : 2 ≤ q) (a : ℕ → k) (ha : a 0 ≠ 0) (m : ℕ) :
    ∃ x : k, x ≠ 0 ∧ (PadicSections.K.cyclicChainPolynomial q a m).eval x = x := by
  classical
  set P := PadicSections.K.cyclicChainPolynomial q a m - X with hP
  have hlt : 1 < q ^ (m+1) := Nat.one_lt_pow (by omega) (by omega)
  have hdeg : P.natDegree = q ^ (m+1) := by
    rw [hP, natDegree_sub_eq_left_of_natDegree_lt
      (by rw [natDegree_X, PadicSections.K.natDegree_cyclicChainPolynomial q hq2 a ha m]; exact hlt),
      PadicSections.K.natDegree_cyclicChainPolynomial q hq2 a ha m]
  have hsep : P.Separable := by
    rw [separable_def]
    have : derivative P = -1 := by simp [hP, derivative_cyclicChainPolynomial_eq_zero q hq0]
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

end G
end PadicSections
