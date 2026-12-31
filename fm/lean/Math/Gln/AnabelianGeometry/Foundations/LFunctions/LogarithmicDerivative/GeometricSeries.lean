import Mathlib

namespace PadicSections
namespace G
namespace CharpolyRevLogDerivative

open PowerSeries

noncomputable def geo {R J : Type} [CommRing R] [Fintype J] [DecidableEq J] (M : Matrix J J R) :
    Matrix J J (PowerSeries R) := fun i j => PowerSeries.mk fun n => (M ^ n) i j

theorem geo_apply {R J : Type} [CommRing R] [Fintype J] [DecidableEq J] (M : Matrix J J R) (i j : J) :
    geo M i j = PowerSeries.mk fun n => (M ^ n) i j := rfl

theorem geo_mul {R J : Type} [CommRing R] [Fintype J] [DecidableEq J] (M : Matrix J J R) :
    (1 - (PowerSeries.X : PowerSeries R) • M.map PowerSeries.C) * geo M = 1 := by
  ext i j n
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, sub_zero, geo_apply, PowerSeries.coeff_mk, pow_zero, Matrix.one_apply,
      Matrix.one_apply]
    split_ifs <;> simp
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, Matrix.mul_apply, map_sum, geo_apply, PowerSeries.coeff_mk, Matrix.one_apply]
    simp only [geo_apply]
    have : ∀ k, PowerSeries.coeff m (M.map PowerSeries.C i k * PowerSeries.mk (fun n => (M ^ n) k j)) =
        M i k * (M ^ m) k j := fun k => by
      rw [Matrix.map_apply, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    simp only [this]
    rw [← Matrix.mul_apply, ← pow_succ']
    split_ifs <;> simp

end CharpolyRevLogDerivative
end G
end PadicSections
