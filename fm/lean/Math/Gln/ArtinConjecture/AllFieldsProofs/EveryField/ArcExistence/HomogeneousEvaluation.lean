import Mathlib.RingTheory.MvPolynomial.Homogeneous
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ArcExistence

theorem eval_mul_const {R : Type} [CommRing R] {n m : ℕ} {Q : MvPolynomial (Fin n) R} (h : Q.IsHomogeneous m) (d : Fin n → R) (s : R) :
    MvPolynomial.eval (fun j => d j * s) Q = s ^ m * MvPolynomial.eval d Q := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hd : ∑ j, e j = m := by
    have := h (MvPolynomial.mem_support_iff.1 he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

end ArtinAllFieldsProofs.ArcExistence
