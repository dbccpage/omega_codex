import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.MultivariateHensel.Taylor

noncomputable section

namespace PadicSections
namespace G

open MvPolynomial

def MvPolynomialJacobian {R : Type} [CommRing R] {n : ℕ} (P : Fin n → MvPolynomial (Fin n) R)
    (c : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => eval c (pderiv j (P i))

def NewtonStepFixedMatrix {R : Type} [CommRing R] {n : ℕ} (P : Fin n → MvPolynomial (Fin n) R)
    (M : Matrix (Fin n) (Fin n) R) (c : Fin n → R) : Fin n → R :=
  c - M.mulVec (fun i => eval c (P i))

theorem mem_span_pow_of_le₂ {R : Type} [CommRing R] (π : R) {k m : ℕ} (h : k ≤ m) (x : R)
    (hx : x ∈ Ideal.span {π ^ m}) : x ∈ Ideal.span {π ^ k} := by
  rw [Ideal.mem_span_singleton] at hx ⊢
  exact (pow_dvd_pow π h).trans hx

theorem newtonStep_mem_span_pow {R : Type} [CommRing R] {n : ℕ} (π : R)
    (P : Fin n → MvPolynomial (Fin n) R) (a : Fin n → R) (M : Matrix (Fin n) (Fin n) R)
    (hM : MvPolynomialJacobian P a * M = 1) (k : ℕ) (c : Fin n → R)
    (hc : ∀ i, c i - a i ∈ Ideal.span {π})
    (hP : ∀ i, eval c (P i) ∈ Ideal.span {π ^ (k + 1)}) :
    (∀ i, NewtonStepFixedMatrix P M c i - a i ∈ Ideal.span {π}) ∧
    (∀ i, eval (NewtonStepFixedMatrix P M c) (P i) ∈ Ideal.span {π ^ (k + 2)}) ∧
    (∀ i, NewtonStepFixedMatrix P M c i - c i ∈ Ideal.span {π ^ (k + 1)}) := by
  set v : Fin n → R := fun i => eval c (P i) with hv
  set h : Fin n → R := -(M.mulVec v) with hh
  have hstep : NewtonStepFixedMatrix P M c = c + h := by
    simp [NewtonStepFixedMatrix, hh, hv, sub_eq_add_neg]
  have hhI : ∀ j, h j ∈ Ideal.span {π ^ (k + 1)} := by
    intro j
    simp only [hh, Pi.neg_apply, Matrix.mulVec, dotProduct]
    exact neg_mem (Ideal.sum_mem _ (fun l _ => Ideal.mul_mem_left _ _ (hP l)))
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [hstep]
    have h1 : h i ∈ Ideal.span {π} := by
      simpa using mem_span_pow_of_le₂ π (Nat.le_add_left 1 k) _ (hhI i)
    have := Ideal.add_mem _ (hc i) h1
    simpa [pow_one, add_sub_right_comm] using this
  · rw [hstep]
    have hrem := eval_add_sub_taylor_mem_sq (Ideal.span {π ^ (k + 1)}) c h hhI (P i)
    rw [Ideal.span_singleton_pow, ← pow_mul] at hrem
    have hrem' := mem_span_pow_of_le₂ π (by omega : k + 2 ≤ (k + 1) * 2) _ hrem
    have hJ : ∑ j, MvPolynomialJacobian P a i j * h j = - v i := by
      have e1 : (MvPolynomialJacobian P a).mulVec h = - v := by
        rw [hh, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]
      have := congrFun e1 i
      simpa [Matrix.mulVec, dotProduct] using this
    have hd : ∀ j, (eval c (pderiv j (P i)) - MvPolynomialJacobian P a i j) * h j
        ∈ Ideal.span {π ^ (k + 2)} := by
      intro j
      have h1 := eval_add_sub_eval_mem (Ideal.span {π}) a (c - a) (fun l => by simpa using hc l)
        (pderiv j (P i))
      have e : a + (c - a) = c := by ext l; simp
      rw [e] at h1
      have h2 := hhI j
      rw [Ideal.mem_span_singleton] at h1 h2 ⊢
      have : π ^ (k + 2) = π * π ^ (k + 1) := by ring
      rw [this]
      exact mul_dvd_mul h1 h2
    have hsum : ∑ j, eval c (pderiv j (P i)) * h j
        = - v i + ∑ j, (eval c (pderiv j (P i)) - MvPolynomialJacobian P a i j) * h j := by
      rw [← hJ, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have hfin := Ideal.add_mem _ hrem' (Ideal.sum_mem (t := Finset.univ) _ (fun j _ => hd j))
    have e2 : eval (c + h) (P i) = (eval (c + h) (P i) - eval c (P i)
        - ∑ j, eval c (pderiv j (P i)) * h j)
        + ∑ j, (eval c (pderiv j (P i)) - MvPolynomialJacobian P a i j) * h j := by
      rw [hsum]; simp only [hv]; ring
    rw [e2]; exact hfin
  · rw [hstep]
    simpa using hhI i

theorem exists_newton_seq {R : Type} [CommRing R] {n : ℕ} (π : R)
    (P : Fin n → MvPolynomial (Fin n) R) (a : Fin n → R)
    (ha : ∀ i, eval a (P i) ∈ Ideal.span {π})
    (hdet : IsUnit (MvPolynomialJacobian P a).det) :
    ∃ c : ℕ → Fin n → R, c 0 = a ∧ (∀ k i, c k i - a i ∈ Ideal.span {π}) ∧
      (∀ k i, eval (c k) (P i) ∈ Ideal.span {π ^ (k + 1)}) ∧
      (∀ k i, c (k + 1) i - c k i ∈ Ideal.span {π ^ (k + 1)}) := by
  set M := (MvPolynomialJacobian P a)⁻¹
  have hM : MvPolynomialJacobian P a * M = 1 := Matrix.mul_nonsing_inv _ hdet
  let c : ℕ → Fin n → R := fun k => (NewtonStepFixedMatrix P M)^[k] a
  have inv : ∀ k, (∀ i, c k i - a i ∈ Ideal.span {π}) ∧
      (∀ i, eval (c k) (P i) ∈ Ideal.span {π ^ (k + 1)}) := by
    intro k
    induction k with
    | zero => exact ⟨fun i => by simp [c], fun i => by simpa [c] using ha i⟩
    | succ k ih =>
      have hs := newtonStep_mem_span_pow π P a M hM k (c k) ih.1 ih.2
      have e : c (k + 1) = NewtonStepFixedMatrix P M (c k) := by
        simp only [c]; rw [Function.iterate_succ_apply']
      rw [e]; exact ⟨hs.1, hs.2.1⟩
  refine ⟨c, rfl, fun k => (inv k).1, fun k => (inv k).2, fun k i => ?_⟩
  have hs := newtonStep_mem_span_pow π P a M hM k (c k) (inv k).1 (inv k).2
  have e : c (k + 1) = NewtonStepFixedMatrix P M (c k) := by
    simp only [c]; rw [Function.iterate_succ_apply']
  rw [e]; exact hs.2.2 i

end G
end PadicSections
