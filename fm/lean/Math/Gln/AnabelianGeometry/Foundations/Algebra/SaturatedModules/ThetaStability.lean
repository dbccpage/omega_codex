import Gln.AnabelianGeometry.Foundations.Algebra.SaturatedModules.PsiLemmas

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open Polynomial PsiSemilinearData

variable (X : FrobeniusLevelData)

def TwistUnit (x0 : Fin X.t → ℕ) : X.A := ∏ j, X.H j ^ (Function.update x0 X.ist 0) j

theorem twistUnit_unit (x0 : Fin X.t → ℕ) : IsUnit (X.TwistUnit x0) := by
  refine ⟨∏ j, (X.h j ^ (X.q ^ (X.κ - 1))) ^ (Function.update x0 X.ist 0) j, ?_⟩
  simp [TwistUnit, H, Units.coe_prod]

theorem thetaOperator_zero_eq_iterate_psi_twistUnit_mul (n0 : ℕ) (x0 : Fin X.t → ℕ) (a : X.A) :
    X.ThetaOperator₂ n0 x0 0 a = (psi X.Dt)^[n0] (X.TwistUnit x0 * a) := rfl

theorem thetaOperator_zero_add (n0 : ℕ) (x0 : Fin X.t → ℕ) (a b : X.A) :
    X.ThetaOperator₂ n0 x0 0 (a + b) = X.ThetaOperator₂ n0 x0 0 a + X.ThetaOperator₂ n0 x0 0 b := by
  rw [thetaOperator_zero_eq_iterate_psi_twistUnit_mul, thetaOperator_zero_eq_iterate_psi_twistUnit_mul, thetaOperator_zero_eq_iterate_psi_twistUnit_mul, mul_add, iterate_psi_add]

theorem thetaOperator_zero_frobenius_mul (n0 : ℕ) (x0 : Fin X.t → ℕ) (b a : X.A) :
    X.ThetaOperator₂ n0 x0 0 (X.Dt.si^[n0] b * a) = b * X.ThetaOperator₂ n0 x0 0 a := by
  rw [thetaOperator_zero_eq_iterate_psi_twistUnit_mul, thetaOperator_zero_eq_iterate_psi_twistUnit_mul, mul_left_comm, psi_iterate_si_iterate_mul]

theorem theta_zero_algebraMap_mul (hX : X.IsFrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ) (c : X.Wk) (a : X.A) :
    X.ThetaOperator₂ n0 x0 0 (algebraMap X.Wk X.A c * a) = algebraMap X.Wk X.A c * X.ThetaOperator₂ n0 x0 0 a := by
  conv_lhs => rw [← si_iterate_algebraMap_Wk X (frobenius_algebraMap_of_isFrobeniusLevelData X hX) n0 c]
  exact thetaOperator_zero_frobenius_mul X n0 x0 _ _

theorem psi_iter_one (hX : X.IsFrobeniusLevelData) (N : ℕ) : (psi X.Dt)^[N] 1 = 1 := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Function.iterate_succ_apply, psi_one_eq_one, ih]

theorem thetaOperator_zero_twistUnit_inv_mul_frobenius (hX : X.IsFrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ) (b : X.A) :
    X.ThetaOperator₂ n0 x0 0 (↑(twistUnit_unit X x0).unit⁻¹ * X.Dt.si^[n0] b) = b := by
  rw [thetaOperator_zero_eq_iterate_psi_twistUnit_mul, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
  have := psi_iterate_si_iterate_mul X n0 b 1
  rw [mul_one] at this
  rw [this, psi_iter_one X hX, mul_one]

def IsThetaStable {n : ℕ} (n0 : ℕ) (x0 : Fin X.t → ℕ) (M : Submodule X.Wk (Fin n → X.A)) : Prop :=
  ∀ m ∈ M, (fun c => X.ThetaOperator₂ n0 x0 0 (m c)) ∈ M

theorem sat_stab (hX : X.IsFrobeniusLevelData) {n : ℕ} (n0 : ℕ) (x0 : Fin X.t → ℕ)
    (M : Submodule X.Wk (Fin n → X.A)) (hM : X.IsMulStable M) (hT : X.IsThetaStable n0 x0 M) :
    X.IsThetaStable n0 x0 (X.PolynomialSaturation M hM) := by
  rintro x ⟨D, hD, hx⟩
  have := finite_of_isFrobeniusLevelData X hX
  obtain ⟨D', hD', hF⟩ := ExpandPowerDivisibility.exists_mul_eq_expand_pow_of_isUnit_coeff X.pk X.κ X.q n0 rfl (maximalIdeal_eq_span_of_isFrobeniusLevelData X hX)
    (pow_level_eq_zero_of_isFrobeniusLevelData X hX) D hD
  refine ⟨D ^ X.κ, hF, ?_⟩
  have h1 := Dy_mul_mem_of_isMulStable X M hM D' _ hx
  have h2 := hT _ h1
  convert h2 using 2 with c
  have e : X.EvalAtCoordinate D' * (X.EvalAtCoordinate D * x c) = X.Dt.si^[n0] (X.EvalAtCoordinate (D ^ X.κ)) * x c := by
    rw [← mul_assoc, ← Dy_map_mul, mul_comm D', hD', Dy_expand_eq_si_iterate X hX]
  rw [e, thetaOperator_zero_frobenius_mul]

theorem sat_u (hX : X.IsFrobeniusLevelData) {n : ℕ} (M : Submodule X.Wk (Fin n → X.A))
    (hM : X.IsMulStable M) (x : Fin n → X.A) (hx : x ∈ X.PolynomialSaturation M hM) :
    (fun c => X.YInverse hX * x c) ∈ X.PolynomialSaturation M hM := by
  apply polynomialSaturation_sat X M hM _ Polynomial.X ⟨1, by simp⟩
  convert hx using 2 with c
  rw [Dy_X_eq_y, ← mul_assoc, y_mul_yInverse, one_mul]

theorem yInverse_pow_mul_mem_polynomialSaturation (hX : X.IsFrobeniusLevelData) {n : ℕ} (M : Submodule X.Wk (Fin n → X.A))
    (hM : X.IsMulStable M) (k : ℕ) (x : Fin n → X.A) (hx : x ∈ X.PolynomialSaturation M hM) :
    (fun c => X.YInverse hX ^ k * x c) ∈ X.PolynomialSaturation M hM := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have := sat_u X hX M hM _ ih
    convert this using 2 with c
    ring

end FrobeniusLevelData
end Hzk
end G
end PadicSections
