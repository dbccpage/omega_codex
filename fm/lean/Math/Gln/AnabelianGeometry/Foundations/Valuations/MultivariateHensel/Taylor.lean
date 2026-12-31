import Mathlib

namespace PadicSections
namespace G

open MvPolynomial

theorem eval_add_sub_taylor_mem_sq {R : Type} [CommRing R] {n : ℕ} (I : Ideal R) (c h : Fin n → R)
    (hh : ∀ j, h j ∈ I) (Q : MvPolynomial (Fin n) R) :
    eval (c + h) Q - eval c Q - ∑ j, eval c (pderiv j Q) * h j ∈ I ^ 2 := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have := Ideal.add_mem _ hp hq
    convert this using 1
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X p i hp =>
    have hL : ∑ j, eval c (pderiv j p) * h j ∈ I :=
      Ideal.sum_mem _ (fun j _ => Ideal.mul_mem_left _ _ (hh j))
    have key : eval (c + h) (p * X i) - eval c (p * X i) - ∑ j, eval c (pderiv j (p * X i)) * h j
        = (eval (c + h) p - eval c p - ∑ j, eval c (pderiv j p) * h j) * (c i + h i)
          + (∑ j, eval c (pderiv j p) * h j) * h i := by
      simp only [pderiv_mul, pderiv_X, eval_mul, eval_add, eval_X, Pi.add_apply, add_mul,
        Finset.sum_add_distrib]
      simp only [Pi.single_apply, apply_ite (eval c), map_one, map_zero, mul_ite, mul_one,
        mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      have hs : ∑ x, eval c (pderiv x p) * c i * h x = c i * ∑ j, eval c (pderiv j p) * h j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hs]
      ring
    rw [key]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) ?_
    rw [pow_two]
    exact Ideal.mul_mem_mul hL (hh i)

theorem eval_add_sub_eval_mem {R : Type} [CommRing R] {n : ℕ} (I : Ideal R) (c h : Fin n → R)
    (hh : ∀ j, h j ∈ I) (Q : MvPolynomial (Fin n) R) :
    eval (c + h) Q - eval c Q ∈ I := by
  have h1 := Ideal.pow_le_self (two_ne_zero) (eval_add_sub_taylor_mem_sq I c h hh Q)
  have h2 : ∑ j, eval c (pderiv j Q) * h j ∈ I :=
    Ideal.sum_mem _ (fun j _ => Ideal.mul_mem_left _ _ (hh j))
  simpa using Ideal.add_mem _ h1 h2

end G
end PadicSections
