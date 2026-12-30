import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.LambdaOperations.AdamsPowerSeries

noncomputable section

namespace PadicSections
namespace G
namespace NewtonIdentitySingle

open HR AdamsPowerSeriesNewton

theorem psJ_single (j : ℕ) (x : Qbˣ) (n : ℤ) :
    groupRingPowerMap j (MonoidAlgebra.single x n) = MonoidAlgebra.single (x ^ j) n := by
  simp [groupRingPowerMap]

theorem satisfiesNewtonIdentity_single_one (x : Qbˣ) : satisfiesNewtonIdentity (MonoidAlgebra.single x 1) := by
  set s : UnitsGroupRing₂ := MonoidAlgebra.single x 1 with hs
  have hU : (lambdaSeriesUnit s : PowerSeries UnitsGroupRing₂) = 1 + PowerSeries.C s * PowerSeries.X := by
    rw [hs, lambdaSeriesUnit_single, zpow_one]; rfl
  have hg : ∀ j, signedAdamsCoeff s j = if j = 0 then 0 else (-1) ^ (j + 1) * s ^ j := by
    intro j
    unfold signedAdamsCoeff
    rw [hs, MonoidAlgebra.single_pow, one_pow, psJ_single]
  have hD : PowerSeries.derivative (R := UnitsGroupRing₂) (1 + PowerSeries.C s * PowerSeries.X) = PowerSeries.C s := by
    rw [map_add, Derivation.leibniz, PowerSeries.derivative_C, PowerSeries.derivative_X,
      Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul]; ring
  refine ⟨?_, ?_⟩
  · rw [hU, hD]
    ext n
    rcases n with _ | n
    · simp [signedAdamsSeries, hg]
    · rw [PowerSeries.coeff_succ_X_mul, add_mul, one_mul, mul_assoc, mul_comm PowerSeries.X,
        map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_mul_X]
      simp only [signedAdamsSeries, PowerSeries.coeff_mk, hg, PowerSeries.coeff_C]
      rcases n with _ | n
      · simp
      · simp only [Nat.add_one_ne_zero, if_false]; ring
  · rw [hU]; simp

theorem satisfiesNewtonIdentity_single (x : Qbˣ) (n : ℤ) : satisfiesNewtonIdentity (MonoidAlgebra.single x n) := by
  induction n using Int.induction_on with
  | zero => rw [MonoidAlgebra.single_zero]; exact satisfiesNewtonIdentity_zero
  | succ k ih =>
    rw [MonoidAlgebra.single_add]; exact satisfiesNewtonIdentity_add _ _ ih (satisfiesNewtonIdentity_single_one x)
  | pred k ih =>
    have : MonoidAlgebra.single x (-(k : ℤ) - 1) = MonoidAlgebra.single x (-(k : ℤ)) +
        -(MonoidAlgebra.single x (1 : ℤ)) := by
      rw [← MonoidAlgebra.single_neg, ← MonoidAlgebra.single_add]; ring_nf
    rw [this]; exact satisfiesNewtonIdentity_add _ _ ih (satisfiesNewtonIdentity_neg _ (satisfiesNewtonIdentity_single_one x))

theorem satisfiesNewtonIdentity_all (e : UnitsGroupRing₂) : satisfiesNewtonIdentity e := by
  induction e using MonoidAlgebra.induction_linear with
  | zero => exact satisfiesNewtonIdentity_zero
  | add a b ha hb => exact satisfiesNewtonIdentity_add a b ha hb
  | single m r => exact satisfiesNewtonIdentity_single m r

end NewtonIdentitySingle
end G
end PadicSections
