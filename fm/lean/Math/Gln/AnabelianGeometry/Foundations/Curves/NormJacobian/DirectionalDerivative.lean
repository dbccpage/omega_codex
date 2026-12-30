import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.Defs

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {k : Type} [Field k]

theorem hasseDeriv_map_ringHom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j : ℕ) (P : R[X]) :
    (hasseDeriv j P).map f = hasseDeriv j (P.map f) := by
  ext n
  simp [hasseDeriv_coeff, coeff_map]

theorem derivative_eval_zero_eq_coeff_one (p : k[X]) : (derivative p).eval 0 = p.coeff 1 := by
  simp [← coeff_zero_eq_eval_zero, coeff_derivative]

theorem eval_zero_aeval_line {σ : Type} (v z : σ → k) (E : MvPolynomial σ k) :
    (MvPolynomial.aeval (fun x => C (z x) + C (v x) * X) E).eval 0 = MvPolynomial.eval z E := by
  induction E using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p y hp => simp [hp]

theorem sum_mul_pderiv_eq_derivative_line {σ : Type} [Fintype σ] [DecidableEq σ] (v z : σ → k) (E : MvPolynomial σ k) :
    ∑ x, v x * MvPolynomial.eval z (MvPolynomial.pderiv x E) =
      (derivative (MvPolynomial.aeval (fun x => C (z x) + C (v x) * X) E)).eval 0 := by
  induction E using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, eval_add, mul_add, Finset.sum_add_distrib, hp, hq]
  | mul_X p y hp =>
    have e1 : ∀ x, MvPolynomial.pderiv x (p * MvPolynomial.X y) =
        p * ((Pi.single x (1 : MvPolynomial σ k) : σ → MvPolynomial σ k) y) + MvPolynomial.X y * MvPolynomial.pderiv x p := by
      intro x
      rw [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul]
    have eR : MvPolynomial.aeval (fun x => C (z x) + C (v x) * X) (p * MvPolynomial.X y) =
        MvPolynomial.aeval (fun x => C (z x) + C (v x) * X) p * (C (z y) + C (v y) * X) := by
      rw [map_mul, MvPolynomial.aeval_X]
    rw [eR, derivative_mul]
    simp only [derivative_add, derivative_C, derivative_mul, derivative_X, zero_add, zero_mul,
      mul_one, eval_add, eval_C, eval_mul, eval_X, mul_zero, add_zero]
    rw [eval_zero_aeval_line, ← hp]
    conv_lhs => simp only [e1, map_add, map_mul, MvPolynomial.eval_X, mul_add, Finset.sum_add_distrib]
    have e2 : ∑ x, v x * (MvPolynomial.eval z p * (MvPolynomial.eval z ((Pi.single x (1 : MvPolynomial σ k) : σ → MvPolynomial σ k) y))) =
        MvPolynomial.eval z p * v y := by
      rw [Finset.sum_eq_single y]
      · simp [mul_comm]
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    rw [e2, Finset.sum_mul, add_comm]
    congr 1
    apply Finset.sum_congr rfl; intro x _; ring

def FirstOrderCoeff (Q : (k[X])[X]) : k[X] := Q.sum fun m q => monomial m (q.coeff 1)

theorem firstOrderCoeff_coeff (Q : (k[X])[X]) (m : ℕ) :
    (FirstOrderCoeff Q).coeff m = (Q.coeff m).coeff 1 := by
  classical
  unfold FirstOrderCoeff
  rw [Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single m]
  · simp
  · intro b _ hb; simp [hb]
  · intro hm; simp [notMem_support_iff.1 hm]

theorem firstOrderCoeff_add (P Q : (k[X])[X]) :
    FirstOrderCoeff (P + Q) = FirstOrderCoeff P + FirstOrderCoeff Q := by
  ext m; simp [firstOrderCoeff_coeff]

theorem derivative_eval_line_eval_zero (Q : (k[X])[X]) (a w : k) :
    (derivative (Q.eval (C a + C w * X))).eval 0 =
      (FirstOrderCoeff Q).eval a + w * (derivative (Q.map (evalRingHom 0))).eval a := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval_add, derivative_add, eval_add, hp, hq, firstOrderCoeff_add, Polynomial.map_add,
      derivative_add, eval_add, eval_add]
    ring
  | monomial n c =>
    have hc1 : FirstOrderCoeff (monomial n c) = monomial n (c.coeff 1) := by
      ext m; rw [firstOrderCoeff_coeff]; simp only [coeff_monomial]; split_ifs <;> simp
    rw [hc1, eval_monomial, derivative_mul, derivative_pow]
    simp only [eval_add, eval_mul, eval_pow, derivative_eval_zero_eq_coeff_one, Polynomial.map_monomial,
      derivative_monomial, eval_monomial, derivative_add, derivative_C, derivative_mul, derivative_X,
      zero_add, zero_mul, mul_one, eval_C, eval_X, mul_zero, add_zero, coe_evalRingHom]
    rw [← coeff_zero_eq_eval_zero]
    ring

end G
end PadicSections
