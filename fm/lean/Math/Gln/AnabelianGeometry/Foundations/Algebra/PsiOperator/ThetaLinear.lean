import Gln.AnabelianGeometry.Foundations.Algebra.PsiOperator.FrobeniusOnPowers

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace PsiThetaBasic

open FrobeniusLevelData

variable {X : FrobeniusLevelData}

local notation "ψ" => PsiSemilinearData.psi X.Dt

theorem psi_add (a a' : X.A) : ψ (a + a') = ψ a + ψ a' :=
  (SemilinearSection.semi_holds X.A X.q X.Dt a a' 0).1

theorem psi_frobenius_mul (a b : X.A) : ψ (X.Dt.si b * a) = b * ψ a :=
  (SemilinearSection.semi_holds X.A X.q X.Dt a 0 b).2

theorem psi_iterate_add (n : ℕ) (a a' : X.A) : ψ^[n] (a + a') = ψ^[n] a + ψ^[n] a' := by
  induction n generalizing a a' with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, psi_add, ih]

theorem psi_iterate_frobenius_iterate_mul (n : ℕ) (a b : X.A) : ψ^[n] (X.Dt.si^[n] b * a) = b * ψ^[n] a := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' (⇑X.Dt.si), Function.iterate_succ_apply (PsiSemilinearData.psi X.Dt),
      psi_frobenius_mul, ih, Function.iterate_succ_apply (PsiSemilinearData.psi X.Dt)]

theorem frobenius_iterate_algebraMap (hX : X.IsFrobeniusLevelData) (n : ℕ) (c : X.Wk) :
    X.Dt.si^[n] (algebraMap X.Wk X.A c) = algebraMap X.Wk X.A c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, PAdicIdealPowers.si_algebraMap_Wk hX]

theorem frobenius_iterate_eq_pow_pow (n : ℕ) (a : X.A) (h : X.Dt.si a = a ^ X.q) :
    X.Dt.si^[n] a = a ^ (X.q ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_pow, h, ← pow_mul, pow_succ, mul_comm]

theorem frobenius_iterate_map_mul (n : ℕ) (a b : X.A) : X.Dt.si^[n] (a * b) = X.Dt.si^[n] a * X.Dt.si^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_mul,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

theorem Th_def (n0 : ℕ) (x0 : Fin X.t → ℕ) (i : ℕ) (a : X.A) :
    X.ThetaOperator₂ n0 x0 i a = ψ^[n0] ((∏ j, X.H j ^ (Function.update x0 X.ist i) j) * a) := rfl

theorem Th_add (n0 : ℕ) (x0 : Fin X.t → ℕ) (i : ℕ) (a a' : X.A) :
    X.ThetaOperator₂ n0 x0 i (a + a') = X.ThetaOperator₂ n0 x0 i a + X.ThetaOperator₂ n0 x0 i a' := by
  simp only [Th_def, mul_add, psi_iterate_add]

theorem theta_frobenius_iterate_mul (n0 : ℕ) (x0 : Fin X.t → ℕ) (i : ℕ) (a b : X.A) :
    X.ThetaOperator₂ n0 x0 i (X.Dt.si^[n0] b * a) = b * X.ThetaOperator₂ n0 x0 i a := by
  simp only [Th_def]
  rw [mul_left_comm, psi_iterate_frobenius_iterate_mul]

theorem Th_W (hX : X.IsFrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ) (i : ℕ) (a : X.A) (c : X.Wk) :
    X.ThetaOperator₂ n0 x0 i (algebraMap X.Wk X.A c * a) = algebraMap X.Wk X.A c * X.ThetaOperator₂ n0 x0 i a := by
  conv_lhs => rw [← frobenius_iterate_algebraMap hX n0 c]
  exact theta_frobenius_iterate_mul n0 x0 i a _

theorem Th_smul (hX : X.IsFrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ) (i : ℕ) (a : X.A) (c : X.Wk) :
    X.ThetaOperator₂ n0 x0 i (c • a) = c • X.ThetaOperator₂ n0 x0 i a := by
  rw [Algebra.smul_def, Algebra.smul_def, Th_W hX]

def ThL (hX : X.IsFrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ) (i : ℕ) : X.A →ₗ[X.Wk] X.A where
  toFun := X.ThetaOperator₂ n0 x0 i
  map_add' := Th_add n0 x0 i
  map_smul' c a := Th_smul hX n0 x0 i a c

theorem Th_y (hX : X.IsFrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ) (i : ℕ) (a : X.A) :
    X.ThetaOperator₂ n0 x0 i (X.Dt.y ^ (X.q ^ n0) * a) = X.Dt.y * X.ThetaOperator₂ n0 x0 i a := by
  rw [← frobenius_iterate_eq_pow_pow n0 _ (PAdicIdealPowers.si_y_eq_y_pow_q hX), theta_frobenius_iterate_mul]

theorem Th_sharp (hX : X.IsFrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ) (i : ℕ) (a b : X.A) :
    X.ThetaOperator₂ n0 x0 i ((b ^ (X.q ^ (X.κ - 1))) ^ (X.q ^ n0) * a) =
      b ^ (X.q ^ (X.κ - 1)) * X.ThetaOperator₂ n0 x0 i a := by
  rw [← frobenius_iterate_eq_pow_pow n0 _ (PAdicIdealPowers.si_pow_q_pow_pred_eq_pow_q hX b), theta_frobenius_iterate_mul]

theorem prod_update (x0 : Fin X.t → ℕ) (i : ℕ) :
    (∏ j, X.H j ^ (Function.update x0 X.ist i) j) =
      (∏ j, X.H j ^ (Function.update x0 X.ist 0) j) * X.H X.ist ^ i := by
  have e : ∀ j, X.H j ^ (Function.update x0 X.ist i) j =
      X.H j ^ (Function.update x0 X.ist 0) j * (if j = X.ist then X.H X.ist ^ i else 1) := by
    intro j
    by_cases hj : j = X.ist
    · subst hj; simp
    · simp [hj]
  rw [Finset.prod_congr rfl (fun j _ => e j), Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp

theorem Th_i (n0 : ℕ) (x0 : Fin X.t → ℕ) (i : ℕ) (a : X.A) :
    X.ThetaOperator₂ n0 x0 i a = X.ThetaOperator₂ n0 x0 0 (X.H X.ist ^ i * a) := by
  simp only [Th_def]; rw [prod_update x0 i, mul_assoc]

end PsiThetaBasic
end Hzk
end G
end PadicSections
