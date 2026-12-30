import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.LambdaOperations.Statements

noncomputable section

namespace PadicSections
namespace G
namespace AdamsPowerSeriesNewton

open HR

def signedAdamsCoeff (e : UnitsGroupRing₂) (j : ℕ) : UnitsGroupRing₂ := if j = 0 then 0 else (-1) ^ (j + 1) * groupRingPowerMap j e

def signedAdamsSeries (e : UnitsGroupRing₂) : PowerSeries UnitsGroupRing₂ := PowerSeries.mk (signedAdamsCoeff e)

def lambdaSeriesUnit (e : UnitsGroupRing₂) : (PowerSeries UnitsGroupRing₂)ˣ := Finsupp.prod e.coeff fun x n => oneAdd x ^ n

theorem lambdaSeries_eq_lambdaSeriesUnit (e : UnitsGroupRing₂) : laT e = (lambdaSeriesUnit e : PowerSeries UnitsGroupRing₂) := rfl

theorem lambdaSeriesUnit_add (a b : UnitsGroupRing₂) : lambdaSeriesUnit (a + b) = lambdaSeriesUnit a * lambdaSeriesUnit b := by
  classical
  unfold lambdaSeriesUnit; rw [MonoidAlgebra.coeff_add]
  exact Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _)

theorem lambdaSeriesUnit_zero : lambdaSeriesUnit 0 = 1 := by
  unfold lambdaSeriesUnit; rw [MonoidAlgebra.coeff_zero, Finsupp.prod_zero_index]

theorem lambdaSeriesUnit_single (m : Qbˣ) (r : ℤ) : lambdaSeriesUnit (MonoidAlgebra.single m r) = oneAdd m ^ r := by
  unfold lambdaSeriesUnit; rw [MonoidAlgebra.coeff_single]; exact Finsupp.prod_single_index (zpow_zero _)

theorem lambdaSeriesUnit_neg (a : UnitsGroupRing₂) : lambdaSeriesUnit (-a) = (lambdaSeriesUnit a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← lambdaSeriesUnit_add, neg_add_cancel, lambdaSeriesUnit_zero]

theorem signedAdamsSeries_add (a b : UnitsGroupRing₂) : signedAdamsSeries (a + b) = signedAdamsSeries a + signedAdamsSeries b := by
  ext k; simp only [signedAdamsSeries, PowerSeries.coeff_mk, map_add, signedAdamsCoeff]
  split_ifs <;> ring

theorem signedAdamsSeries_neg (a : UnitsGroupRing₂) : signedAdamsSeries (-a) = - signedAdamsSeries a := by
  ext k; simp only [signedAdamsSeries, PowerSeries.coeff_mk, map_neg, signedAdamsCoeff]
  split_ifs <;> ring

def satisfiesNewtonIdentity (e : UnitsGroupRing₂) : Prop :=
  PowerSeries.X * PowerSeries.derivative (R := UnitsGroupRing₂) (lambdaSeriesUnit e : PowerSeries UnitsGroupRing₂) =
      (lambdaSeriesUnit e : PowerSeries UnitsGroupRing₂) * signedAdamsSeries e ∧
    PowerSeries.constantCoeff (lambdaSeriesUnit e : PowerSeries UnitsGroupRing₂) = 1

theorem satisfiesNewtonIdentity_zero : satisfiesNewtonIdentity 0 := by
  refine ⟨?_, ?_⟩
  · have : signedAdamsSeries 0 = 0 := by
      ext k; simp [signedAdamsSeries, signedAdamsCoeff]
    rw [lambdaSeriesUnit_zero, this]; simp
  · rw [lambdaSeriesUnit_zero]; simp

theorem satisfiesNewtonIdentity_add (a b : UnitsGroupRing₂) (ha : satisfiesNewtonIdentity a) (hb : satisfiesNewtonIdentity b) : satisfiesNewtonIdentity (a + b) := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  refine ⟨?_, ?_⟩
  · rw [lambdaSeriesUnit_add, signedAdamsSeries_add, Units.val_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    linear_combination (lambdaSeriesUnit a : PowerSeries UnitsGroupRing₂) * hb1 + (lambdaSeriesUnit b : PowerSeries UnitsGroupRing₂) * ha1
  · rw [lambdaSeriesUnit_add, Units.val_mul, map_mul, ha2, hb2, mul_one]

theorem satisfiesNewtonIdentity_neg (a : UnitsGroupRing₂) (ha : satisfiesNewtonIdentity a) : satisfiesNewtonIdentity (-a) := by
  obtain ⟨ha1, ha2⟩ := ha
  have hinv : ((lambdaSeriesUnit a)⁻¹ : (PowerSeries UnitsGroupRing₂)ˣ).val * (lambdaSeriesUnit a).val = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  refine ⟨?_, ?_⟩
  · rw [lambdaSeriesUnit_neg, signedAdamsSeries_neg, PowerSeries.derivative_inv]
    linear_combination (-(((lambdaSeriesUnit a)⁻¹ : (PowerSeries UnitsGroupRing₂)ˣ).val) ^ 2) * ha1 +
      (-((((lambdaSeriesUnit a)⁻¹ : (PowerSeries UnitsGroupRing₂)ˣ).val) * signedAdamsSeries a)) * hinv
  · have := congrArg PowerSeries.constantCoeff hinv
    rw [map_mul, ha2, mul_one, map_one] at this
    rw [lambdaSeriesUnit_neg, this]

end AdamsPowerSeriesNewton
end G
end PadicSections
