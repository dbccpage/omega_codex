import Mathlib

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {X Y G : Type} [CommGroup G]

def divisorProdPow (ω : X → G) (D : X →₀ ℤ) : G := D.prod fun Q n => ω Q ^ n

theorem divisorProdPow_add (ω : X → G) (D E : X →₀ ℤ) : divisorProdPow ω (D + E) = divisorProdPow ω D * divisorProdPow ω E := by
  unfold divisorProdPow
  exact Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _)

theorem divisorProdPow_zero (ω : X → G) : divisorProdPow ω 0 = 1 := by simp [divisorProdPow]

theorem divisorProdPow_neg (ω : X → G) (D : X →₀ ℤ) : divisorProdPow ω (-D) = (divisorProdPow ω D)⁻¹ := by
  have h := divisorProdPow_add ω D (-D)
  rw [add_neg_cancel, divisorProdPow_zero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem divisorProdPow_sub (ω : X → G) (D E : X →₀ ℤ) : divisorProdPow ω (D - E) = divisorProdPow ω D * (divisorProdPow ω E)⁻¹ := by
  rw [sub_eq_add_neg, divisorProdPow_add, divisorProdPow_neg]

theorem divisorProdPow_map (ω : X → G) (f : Y → X) (D : Y →₀ ℤ) :
    divisorProdPow ω (Finsupp.mapDomain f D) = divisorProdPow (ω ∘ f) D := by
  unfold divisorProdPow
  exact Finsupp.prod_mapDomain_index (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _)

theorem divisorProdPow_mul (ω ω' : X → G) (D : X →₀ ℤ) :
    divisorProdPow (fun Q => ω Q * ω' Q) D = divisorProdPow ω D * divisorProdPow ω' D := by
  unfold divisorProdPow
  rw [← Finsupp.prod_mul]
  exact Finsupp.prod_congr fun Q _ => mul_zpow _ _ _

theorem divisorProdPow_const (c : G) (D : X →₀ ℤ) : divisorProdPow (fun _ => c) D = c ^ (D.sum fun _ n => n) := by
  unfold divisorProdPow Finsupp.prod Finsupp.sum
  induction D.support using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add]

theorem divisorProdPow_eq (ω : X → G) (D : X →₀ ℤ) : divisorProdPow ω D = ∏ Q ∈ D.support, ω Q ^ D Q := rfl

end FunctionFieldLFunctionRoots
end G
end PadicSections
