import Gln.ForMathlib.Derivation.Basic
import Gln.ForMathlib.Polynomial.Divisibility.Relations
later_mathlib

open MvPolynomial

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] {x : ι → A}

section Relations

variable [IsDomain R] {P : MvPolynomial ι R}

theorem MvPolynomial.eq_C_of_pderiv_eq_zero (closed : ∀ i, pderiv i P = 0)
    (small : ∀ m ∈ P.support, ∀ i, ∀ k < m i, (k + 1 : R) ≠ 0) : P = C (P.coeff 0) := by
  refine totalDegree_eq_zero_iff_eq_C.1 <| (totalDegree_eq_zero_iff _ P).2 fun m hm i ↦ ?_
  by_contra pos
  obtain ⟨m, rfl⟩ : ∃ n, m = n + .single i 1 := le_iff_exists_add'.1 (by simp; omega)
  have term : P.coeff (m + .single i 1) * (m i + 1) = 0 := by simp [← coeff_pderiv, closed]
  exact mul_ne_zero (mem_support_iff.1 hm) (small _ hm i (m i) (by simp)) term

variable [FaithfulSMul R A]

theorem MvPolynomial.eq_zero_of_forall_aeval_pderiv_eq_zero
    (stable : ∀ i (P : MvPolynomial ι R), aeval x P = 0 → aeval x (pderiv i P) = 0)
    (root : aeval x P = 0) (small : ∀ m ∈ P.support, ∀ i, ∀ k < m i, (k + 1 : R) ≠ 0) : P = 0 := by
  induction degree : P.totalDegree using Nat.strong_induction_on generalizing P with | _ n ih
  subst degree
  have closed (i) : pderiv i P = 0 := by
    by_contra ne
    refine ne (ih _ (totalDegree_pderiv_lt ne) (stable i P root) (fun m hm j k lt ↦ ?_) rfl)
    have mem : m + .single i 1 ∈ P.support := by
      rw [mem_support_iff, coeff_pderiv] at hm
      exact mem_support_iff.2 (left_ne_zero_of_mul hm)
    exact small _ mem j k (lt.trans_le (by simp))
  rw [eq_C_of_pderiv_eq_zero closed small] at root ⊢
  simpa using root

theorem AlgebraicIndependent.of_aeval_pderiv_eq_zero [CharZero R]
    (stable : ∀ i (P : MvPolynomial ι R), aeval x P = 0 → aeval x (pderiv i P) = 0) :
    AlgebraicIndependent R x :=
  algebraicIndependent_iff.2 fun _ root ↦
    eq_zero_of_forall_aeval_pderiv_eq_zero stable root (by simp [Nat.cast_add_one_ne_zero])

end Relations

namespace Derivation

variable [IsDomain A] [Fintype ι] [DecidableEq ι] (D : ι → Derivation R A A)

section Jacobian

variable (ne : (Matrix.of fun i j ↦ D j (x i)).det ≠ 0)
include ne

theorem aeval_pderiv_eq_zero_of_det_ne_zero (i) (P : MvPolynomial ι R) (root : aeval x P = 0) :
    aeval x (pderiv i P) = 0 := by
  have chain_rule : Matrix.vecMul (fun i ↦ aeval x (pderiv i P)) (.of fun i j ↦ D j (x i)) = 0 := by
    ext j
    simpa [root, Matrix.vecMul, dotProduct] using ((D j).map_aeval_eq_sum_pderiv x P).symm
  exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero ne chain_rule) i

theorem algebraicIndependent_of_det_ne_zero [IsDomain R] [CharZero R] [FaithfulSMul R A] :
    AlgebraicIndependent R x :=
  .of_aeval_pderiv_eq_zero (aeval_pderiv_eq_zero_of_det_ne_zero D ne)

theorem linearIndependent_monomial_of_det_ne_zero (p : ℕ) [CharP A p] {S : Subring A}
    (constant : ∀ c ∈ S, ∀ j, D j c = 0) :
    LinearIndependent S fun α : ι → Fin p ↦ ∏ i, x i ^ (α i : ℕ) := by
  let D' (j) := (D j).extendScalars S fun c ↦ constant c c.2 j
  let m (α : ι → Fin p) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm (α ·)
  have injective : m.Injective := (Equiv.injective _).comp Fin.val_injective.comp_left
  refine Fintype.linearIndependent_iff.2 fun a relation α ↦ ?_
  let P := ∑ α, monomial (m α) (a α)
  have root : aeval x P = 0 := by simpa [P, aeval_monomial, m, Algebra.smul_def] using relation
  have small (n) (mem : n ∈ P.support) (i k) (lt : k < n i) : (k + 1 : S) ≠ 0 := by
    obtain ⟨β, rfl⟩ : ∃ β, m β = n := by
      contrapose! mem
      simp [P, mem]
    have not_dvd : ¬ p ∣ k + 1 := Nat.not_dvd_of_pos_of_lt k.succ_pos (lt_of_le_of_lt lt (β i).2)
    exact mod_cast (CharP.cast_eq_zero_iff S p _).not.2 not_dvd
  have zero : P = 0 :=
    eq_zero_of_forall_aeval_pderiv_eq_zero (aeval_pderiv_eq_zero_of_det_ne_zero D' ne) root small
  simpa [P, coeff_sum, injective.eq_iff] using congr(($zero).coeff (m α))

end Jacobian

variable {D} in
theorem linearIndependent_monomial {p : ℕ} [CharP A p] {u : A} (ne : u ≠ 0)
    (dual : ∀ i j, D i (x j) = if i = j then u else 0) {S : Subring A}
    (constant : ∀ c ∈ S, ∀ i, D i c = 0) (_ : ∀ c, c ^ p ∈ S) :
    LinearIndependent S fun α : ι → Fin p ↦ ∏ i, x i ^ (α i : ℕ) := by
  have jacobian : (Matrix.of fun i j ↦ D j (x i)) = .diagonal fun _ ↦ u := by
    ext i j
    simp [dual, Matrix.diagonal_apply, eq_comm]
  exact linearIndependent_monomial_of_det_ne_zero D (by simp [jacobian, ne]) p constant

end Derivation
