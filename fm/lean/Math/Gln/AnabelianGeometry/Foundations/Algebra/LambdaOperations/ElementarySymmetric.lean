import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.LambdaOperations.Statements

noncomputable section

namespace PadicSections
namespace G
namespace LambdaOperationSums

open HR

def laU (e : UnitsGroupRing₂) : (PowerSeries UnitsGroupRing₂)ˣ := Finsupp.prod e.coeff fun x n => oneAdd x ^ n

theorem lambdaSeries_eq_coe_lambdaUnit (e : UnitsGroupRing₂) : laT e = (laU e : PowerSeries UnitsGroupRing₂) := rfl

theorem lambdaUnit_add (a b : UnitsGroupRing₂) : laU (a + b) = laU a * laU b := by
  classical
  unfold laU; rw [MonoidAlgebra.coeff_add]
  exact Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _)

theorem lambdaUnit_zero : laU 0 = 1 := by
  unfold laU; rw [MonoidAlgebra.coeff_zero, Finsupp.prod_zero_index]

theorem lambdaUnit_single (m : Qbˣ) : laU (MonoidAlgebra.single m 1) = oneAdd m := by
  unfold laU; rw [MonoidAlgebra.coeff_single, Finsupp.prod_single_index (zpow_zero _), zpow_one]

theorem lambdaUnit_sum {ι : Type} [DecidableEq ι] (s : Finset ι) (g : ι → UnitsGroupRing₂) :
    laU (∑ j ∈ s, g j) = ∏ j ∈ s, laU (g j) := by
  induction s using Finset.induction_on with
  | empty => simp [lambdaUnit_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, lambdaUnit_add, ih]

theorem lambdaSeries_sum_single {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Qbˣ) :
    laT (∑ j ∈ s, MonoidAlgebra.single (f j) (1 : ℤ)) =
      ∏ j ∈ s, (PowerSeries.C (MonoidAlgebra.single (f j) (1 : ℤ)) * PowerSeries.X + 1) := by
  rw [lambdaSeries_eq_coe_lambdaUnit, lambdaUnit_sum, Units.coe_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [lambdaUnit_single, oneAdd, IsUnit.unit_spec, add_comm]

theorem single_prod {ι : Type} (t : Finset ι) (f : ι → Qbˣ) :
    ∏ j ∈ t, MonoidAlgebra.single (f j) (1 : ℤ) = MonoidAlgebra.single (∏ j ∈ t, f j) (1 : ℤ) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [MonoidAlgebra.one_def]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, MonoidAlgebra.single_mul_single, one_mul]

theorem groupRingLambdaCoeff_sum_single {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Qbˣ) (i : ℕ) :
    groupRingLambdaCoeff i (∑ j ∈ s, MonoidAlgebra.single (f j) (1 : ℤ)) =
      ∑ t ∈ s.powersetCard i, MonoidAlgebra.single (∏ j ∈ t, f j) (1 : ℤ) := by
  unfold groupRingLambdaCoeff
  rw [lambdaSeries_sum_single, Finset.prod_add]
  simp_rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, ← map_prod,
    single_prod, map_sum, PowerSeries.coeff_C_mul_X_pow]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.powersetCard_eq_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext t; simp [eq_comm]

end LambdaOperationSums
end G
end PadicSections
