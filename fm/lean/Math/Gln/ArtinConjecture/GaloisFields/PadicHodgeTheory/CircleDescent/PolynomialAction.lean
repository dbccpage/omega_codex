import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CircleDescent.GaloisRatio
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CircleDescent.CyclotomicLogarithm
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent Polynomial
namespace ArtinGaloisProofs.CircleCohomologyDescent
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def T (z : Fl p) (P : (Fl p)[X]) (x : Circ p) : Circ p := P.sum fun k a => a • circleMulXPow z k x

theorem mulX_smul (z : Fl p) (k : ℕ) (a : Fl p) (x : Circ p) : circleMulXPow z k (a • x) = a • circleMulXPow z k x := by
  ext n; simp only [circleMulXPow_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

theorem T_add (z : Fl p) (P Q : (Fl p)[X]) (x : Circ p) : T z (P + Q) x = T z P x + T z Q x := by
  unfold T; rw [Polynomial.sum_add_index]
  · intro i; simp
  · intro i a b; rw [add_smul]

theorem T_monomial (z : Fl p) (k : ℕ) (a : Fl p) (x : Circ p) : T z (monomial k a) x = a • circleMulXPow z k x := by
  unfold T; rw [Polynomial.sum_monomial_index]; simp

theorem T_x_add (z : Fl p) (P : (Fl p)[X]) (x y : Circ p) : T z P (x + y) = T z P x + T z P y := by
  unfold T Polynomial.sum; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [mulX_add, smul_add]

theorem T_x_smul (z : Fl p) (P : (Fl p)[X]) (a : Fl p) (x : Circ p) : T z P (a • x) = a • T z P x := by
  unfold T Polynomial.sum; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [mulX_smul, smul_comm]

theorem polyAction_mulX (z : Fl p) (P : (Fl p)[X]) (j : ℕ) (x : Circ p) : T z P (circleMulXPow z j x) = circleMulXPow z j (T z P x) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [T_add, T_add, hP, hQ, mulX_add]
  | monomial k a => rw [T_monomial, T_monomial, mulX_smul, mulX_mulX, mulX_mulX, add_comm]

theorem T_mul (z : Fl p) (P Q : (Fl p)[X]) (x : Circ p) : T z (P * Q) x = T z P (T z Q x) := by
  induction P using Polynomial.induction_on' with
  | add P1 P2 h1 h2 => rw [add_mul, T_add, T_add, h1, h2]
  | monomial k a =>
    induction Q using Polynomial.induction_on' with
    | add Q1 Q2 h1 h2 => rw [mul_add, T_add, T_add, h1, h2, T_x_add]
    | monomial j b =>
      rw [monomial_mul_monomial, T_monomial, T_monomial, T_monomial, mulX_smul, mul_smul, mulX_mulX]

theorem galoisMapCirc_smul (z : Fl p) (g : Γ p) (a : Fl p) (x : Circ p) : untwistedCircleAction z g (a • x) = σF g a • untwistedCircleAction z g x := by
  ext n; simp only [untwistedCircleAction_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul]; ring

theorem galoisMapCirc_polyAction (z : Fl p) (g : Γ p) (P : (Fl p)[X]) (x : Circ p) :
    untwistedCircleAction z g (T z P x) = T z (P.map (σF g)) (untwistedCircleAction z g x) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [T_add, galoisMapCirc_add, hP, hQ, Polynomial.map_add, T_add]
  | monomial k a => rw [T_monomial, galoisMapCirc_smul, galoisMapCirc_mulX, Polynomial.map_monomial, T_monomial]

theorem act_eq_T (z : Fl p) (c : ℕ) (g : Γ p) (x : Circ p) :
    act z c g x = T z ((X + 1) ^ ((ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ g).appr c)) (untwistedCircleAction z g x) := by
  unfold ArtinGalois.FrobeniusAnnulusCircle.act T
  rw [Polynomial.sum_over_range' _ (fun n => by simp) ((ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ g).appr c + 1)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_X_add_one_pow]
  · calc ((X + 1 : (Fl p)[X]) ^ _).natDegree ≤ _ * (X + 1 : (Fl p)[X]).natDegree := Polynomial.natDegree_pow_le
      _ = _ := by rw [show (X + 1 : (Fl p)[X]) = X + C 1 by simp, Polynomial.natDegree_X_add_C, mul_one]
      _ < _ := Nat.lt_succ_self _

end
end ArtinGaloisProofs.CircleCohomologyDescent
