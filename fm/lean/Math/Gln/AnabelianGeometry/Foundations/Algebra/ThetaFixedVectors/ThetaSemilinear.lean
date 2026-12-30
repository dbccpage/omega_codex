import Gln.AnabelianGeometry.Foundations.Algebra.ThetaFixedVectors.Basic

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open PsiSemilinearData

variable (X : FrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ)

def TwistProduct (i : ℕ) : X.A := ∏ j, X.H j ^ (Function.update x0 X.ist i) j

theorem twistProduct_succ (i : ℕ) : TwistProduct X x0 (i + 1) = TwistProduct X x0 i * X.H X.ist := by
  unfold TwistProduct
  have e : ∀ j, X.H j ^ (Function.update x0 X.ist (i + 1)) j =
      X.H j ^ (Function.update x0 X.ist i) j * (if j = X.ist then X.H X.ist else 1) := by
    intro j
    by_cases hj : j = X.ist
    · subst hj; simp [pow_succ]
    · simp [hj, Function.update_of_ne hj]
  rw [Finset.prod_congr rfl (fun j _ => e j), Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp

theorem twistProduct_add (i m : ℕ) : TwistProduct X x0 (i + m) = TwistProduct X x0 i * X.H X.ist ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [← add_assoc, twistProduct_succ, ih, pow_succ, mul_assoc]

theorem thetaOperator_eq_iterate_psi_twistProduct_mul (i : ℕ) (a : X.A) :
    X.ThetaOperator₂ n0 x0 i a = (psi X.Dt)^[n0] (TwistProduct X x0 i * a) := rfl

theorem thetaOperator_map_add (i : ℕ) (a b : X.A) :
    X.ThetaOperator₂ n0 x0 i (a + b) = X.ThetaOperator₂ n0 x0 i a + X.ThetaOperator₂ n0 x0 i b := by
  simp only [thetaOperator_eq_iterate_psi_twistProduct_mul, mul_add, iterate_psi_add]

theorem thetaOperator_algebraMap_mul (hW : ∀ c : X.Wk, X.Dt.si (algebraMap X.Wk X.A c) = algebraMap X.Wk X.A c)
    (i : ℕ) (c : X.Wk) (a : X.A) :
    X.ThetaOperator₂ n0 x0 i (algebraMap X.Wk X.A c * a) = algebraMap X.Wk X.A c * X.ThetaOperator₂ n0 x0 i a := by
  have h := psi_iterate_si_iterate_mul X n0 (algebraMap X.Wk X.A c) (TwistProduct X x0 i * a)
  rw [si_iterate_algebraMap_Wk X hW] at h
  simp only [thetaOperator_eq_iterate_psi_twistProduct_mul]
  rw [mul_left_comm, h]

theorem thetaOperator_index_add (i m : ℕ) (a : X.A) :
    X.ThetaOperator₂ n0 x0 (i + m) a = X.ThetaOperator₂ n0 x0 i (X.H X.ist ^ m * a) := by
  simp only [thetaOperator_eq_iterate_psi_twistProduct_mul, twistProduct_add, mul_assoc]

theorem thetaOperator_coordinate_pow_q_mul (hy : X.Dt.si X.Dt.y = X.Dt.y ^ X.q) (i : ℕ) (a : X.A) :
    X.ThetaOperator₂ n0 x0 i (X.Dt.y ^ (X.q ^ n0) * a) = X.Dt.y * X.ThetaOperator₂ n0 x0 i a := by
  have h := psi_iterate_si_iterate_mul X n0 X.Dt.y (TwistProduct X x0 i * a)
  rw [si_iterate_y_eq_pow X hy] at h
  simp only [thetaOperator_eq_iterate_psi_twistProduct_mul]
  rw [mul_left_comm, h]

theorem thetaOperator_coordinate_pow_q_pow_mul (hy : X.Dt.si X.Dt.y = X.Dt.y ^ X.q) (i e : ℕ) (a : X.A) :
    X.ThetaOperator₂ n0 x0 i ((X.Dt.y ^ (X.q ^ n0)) ^ e * a) = X.Dt.y ^ e * X.ThetaOperator₂ n0 x0 i a := by
  induction e generalizing a with
  | zero => simp
  | succ e ih => rw [pow_succ', mul_assoc, thetaOperator_coordinate_pow_q_mul X n0 x0 hy, ih, pow_succ', mul_assoc]

end FrobeniusLevelData
end Hzk
end G
end PadicSections
