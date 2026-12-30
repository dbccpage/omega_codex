import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NormJacobian.DirectionalDerivative

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {k : Type} [Field k] {s g : ℕ}

def LineSubstPolynomial (Th : Polynomial (MvPolynomial (Fin s) k)) (u : Fin s → k) : (k[X])[X] :=
  Th.map (MvPolynomial.aeval (fun r => C (u r) * X)).toRingHom

def LineSubstFirstOrderCoeff (Th : Polynomial (MvPolynomial (Fin s) k)) (u : Fin s → k) : k[X] :=
  FirstOrderCoeff (LineSubstPolynomial Th u)

theorem eval_aeval_line_subst (u : Fin s → k) (ε : k) (q : MvPolynomial (Fin s) k) :
    (MvPolynomial.aeval (fun r => C (u r) * X) q).eval ε = MvPolynomial.eval (fun r => u r * ε) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p y hp => simp [hp]

theorem lineSubstPolynomial_map_evalRingHom (Th : Polynomial (MvPolynomial (Fin s) k)) (u : Fin s → k) (ε : k) :
    (LineSubstPolynomial Th u).map (evalRingHom ε) = Th.map (MvPolynomial.eval (fun r => u r * ε)) := by
  unfold LineSubstPolynomial
  rw [Polynomial.map_map]
  congr 1
  ext q
  · simp
  · simp

theorem eval_hasseDerivativeEquation_eq_hasseDeriv_eval (Th : Polynomial (MvPolynomial (Fin s) k)) (c : Fin s → k) (ta : Fin g → k)
    (i : Fin g) (j : ℕ) :
    MvPolynomial.eval (Sum.elim c ta) (HasseDerivativeEquation Th i j) =
      (hasseDeriv j (Th.map (MvPolynomial.eval c))).eval (ta i) := by
  unfold HasseDerivativeEquation
  rw [Polynomial.hom_eval₂, ← hasseDeriv_map_ringHom, eval_map]
  congr 1
  · ext q
    · simp
    · simp
  · simp

theorem firstOrderCoeff_hasseDeriv (Q : (k[X])[X]) (j : ℕ) :
    FirstOrderCoeff (hasseDeriv j Q) = hasseDeriv j (FirstOrderCoeff Q) := by
  ext m
  rw [firstOrderCoeff_coeff, hasseDeriv_coeff, hasseDeriv_coeff, firstOrderCoeff_coeff]
  rw [← Polynomial.C_eq_natCast, coeff_C_mul]

theorem derivative_hasseDeriv_eq_smul (p : k[X]) (j : ℕ) :
    derivative (hasseDeriv j p) = ((j + 1 : ℕ) : k) • hasseDeriv (j + 1) p := by
  have h := LinearMap.congr_fun (hasseDeriv_comp (R := k) 1 j) p
  rw [hasseDeriv_one] at h
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply] at h
  rw [h, Nat.choose_one_right, add_comm 1 j, Nat.cast_smul_eq_nsmul]

theorem hasseDerivativeEquation_directional_derivative (Th : Polynomial (MvPolynomial (Fin s) k)) (ta : Fin g → k)
    (v : Fin s ⊕ Fin g → k) (i : Fin g) (j : ℕ) :
    ∑ x, v x * MvPolynomial.eval (Sum.elim 0 ta) (MvPolynomial.pderiv x (HasseDerivativeEquation Th i j)) =
      (hasseDeriv j (LineSubstFirstOrderCoeff Th (v ∘ Sum.inl))).eval (ta i) +
        v (Sum.inr i) * (((j + 1 : ℕ) : k) *
          (hasseDeriv (j + 1) (Th.map (MvPolynomial.eval 0))).eval (ta i)) := by
  rw [sum_mul_pderiv_eq_derivative_line]
  have eA : MvPolynomial.aeval (fun x => C (Sum.elim 0 ta x) + C (v x) * X) (HasseDerivativeEquation Th i j) =
      (hasseDeriv j (LineSubstPolynomial Th (v ∘ Sum.inl))).eval (C (ta i) + C (v (Sum.inr i)) * X) := by
    unfold HasseDerivativeEquation LineSubstPolynomial
    rw [← hasseDeriv_map_ringHom, eval_map]
    have := Polynomial.hom_eval₂ (hasseDeriv j Th) (MvPolynomial.rename Sum.inl).toRingHom
      (MvPolynomial.aeval (fun x => C (Sum.elim 0 ta x) + C (v x) * X)).toRingHom
      (MvPolynomial.X (Sum.inr i))
    refine this.trans ?_
    congr 1
    · ext q
      · simp
      · simp
    · simp
  rw [eA, derivative_eval_line_eval_zero, firstOrderCoeff_hasseDeriv, hasseDeriv_map_ringHom, lineSubstPolynomial_map_evalRingHom]
  unfold LineSubstFirstOrderCoeff
  rw [derivative_hasseDeriv_eq_smul, eval_smul, smul_eq_mul]
  have e0 : (fun r => (v ∘ Sum.inl) r * (0 : k)) = 0 := by funext r; simp
  rw [e0]

end G
end PadicSections
