import Gln.AnabelianGeometry.Foundations.LFunctions.EulerProducts.Defs

namespace PadicSections
namespace G
namespace EulerProductSplitting

open PowerSeries PadicSections.G.EulerProductSignedSet

variable {F : Type} [Field F]

theorem oneSubU_coe (b : F) :
    ((oneSubU b : (PowerSeries F)ˣ) : PowerSeries F) =
      (((1 : Polynomial F) - Polynomial.C b * Polynomial.X : Polynomial F) : PowerSeries F) := by
  rw [oneSubU, IsUnit.unit_spec]
  simp [Polynomial.coe_sub, Polynomial.coe_C, Polynomial.coe_X]

theorem oneSubU_inv_coeff (a : F) (j : ℕ) :
    coeff j (((oneSubU a)⁻¹ : (PowerSeries F)ˣ) : PowerSeries F) = a ^ j := by
  have hg : (mk (fun n => a ^ n) : PowerSeries F) * (1 - C a * X) = 1 := by
    have e := congrArg (rescale a) (mk_one_mul_one_sub_eq_one (S := F))
    rw [map_mul, map_sub, map_one, rescale_X] at e
    have e2 : rescale a (mk 1 : PowerSeries F) = mk (fun n => a ^ n) := by
      ext n; simp [coeff_rescale]
    rwa [e2] at e
  have hu : ((oneSubU a : (PowerSeries F)ˣ) : PowerSeries F) = 1 - C a * X := by
    rw [oneSubU, IsUnit.unit_spec]
  have : (((oneSubU a)⁻¹ : (PowerSeries F)ˣ) : PowerSeries F) = mk (fun n => a ^ n) := by
    calc (((oneSubU a)⁻¹ : (PowerSeries F)ˣ) : PowerSeries F)
        = (mk (fun n => a ^ n) * (1 - C a * X)) * (((oneSubU a)⁻¹ : (PowerSeries F)ˣ) : PowerSeries F) := by
          rw [hg, one_mul]
      _ = mk (fun n => a ^ n) := by
          rw [← hu, mul_assoc, Units.mul_inv, mul_one]
  rw [this, coeff_mk]

theorem euler_neg (n : F →₀ ℤ) : euler (-n) = (euler n)⁻¹ := by
  unfold euler Finsupp.prod
  rw [Finsupp.support_neg, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl (fun b _ => ?_)
  rw [Finsupp.neg_apply]
  show oneSubU b ^ (-(-n b)) = (oneSubU b ^ (-(n b)))⁻¹
  rw [neg_neg, zpow_neg, inv_inv]

theorem euler_split [DecidableEq F] (n : F →₀ ℤ) (a : F) (ha : a ∈ n.support) :
    euler n * ∏ b ∈ n.support.erase a, (oneSubU b) ^ ((n b).natAbs : ℤ) =
      (oneSubU a) ^ (-(n a)) * ∏ b ∈ n.support.erase a, (oneSubU b) ^ (((n b).natAbs : ℤ) - n b) := by
  unfold euler Finsupp.prod
  rw [← Finset.mul_prod_erase _ _ ha, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl (fun b _ => ?_)
  rw [← zpow_add]; congr 1; ring

end EulerProductSplitting
end G
end PadicSections
