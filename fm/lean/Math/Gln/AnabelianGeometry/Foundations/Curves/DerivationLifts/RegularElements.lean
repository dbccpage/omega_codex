import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.RegularCombinations

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (g : Ω → Ω) (hg0 : g 0 = 0)
  (hga : ∀ r s, g (r + s) = g r + g s)
include hg0

theorem finsupp_sum_single_map_smul (x : F) (r : Ω) :
    (Finsupp.single x r).sum (fun y s => g s • y) = g r • x :=
  Finsupp.sum_single_index (by rw [hg0, zero_smul])

include hga in
theorem finsupp_sum_add_map_smul (w₁ w₂ : F →₀ Ω) :
    (w₁ + w₂).sum (fun y s => g s • y) = w₁.sum (fun y s => g s • y) + w₂.sum (fun y s => g s • y) :=
  Finsupp.sum_add_index' (fun _ => by rw [hg0, zero_smul]) (fun _ _ _ => by rw [hga, add_smul])

include hga in
theorem finsupp_sum_sub_map_smul (w₁ w₂ : F →₀ Ω) :
    (w₁ - w₂).sum (fun y s => g s • y) = w₁.sum (fun y s => g s • y) - w₂.sum (fun y s => g s • y) := by
  have := finsupp_sum_add_map_smul g hg0 hga (w₁ - w₂) w₂
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

include hga in
theorem finsupp_sum_finset_sum_smul {ι : Type} (s : Finset ι) (w : ι → F →₀ Ω) :
    (∑ k ∈ s, w k).sum (fun y s => g s • y) = ∑ k ∈ s, (w k).sum (fun y s => g s • y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, finsupp_sum_add_map_smul g hg0 hga, ih]
end

def IsIntegralWithDerivative {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) (δ : C.F → C.F) (V : C.CurvePlace₂) (y : C.F) : Prop :=
  y ∈ C.FunctionSubfieldOver L ∧ y ∈ V.1 ∧ δ y ∈ V.1

theorem isIntegralWithDerivative_add {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) (D : Ω → Ω) (δ : C.F → C.F) (hδ : IsDerivationLiftToFunctions C L D δ) (V : C.CurvePlace₂) (x y : C.F)
    (hx : IsIntegralWithDerivative C L δ V x) (hy : IsIntegralWithDerivative C L δ V y) : IsIntegralWithDerivative C L δ V (x + y) :=
  ⟨(C.FunctionSubfieldOver L).add_mem hx.1 hy.1, V.1.add_mem _ _ hx.2.1 hy.2.1, by
    rw [(hδ.1 _ hx.1 _ hy.1).2.1]; exact V.1.add_mem _ _ hx.2.2 hy.2.2⟩

theorem isIntegralWithDerivative_mul {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) (D : Ω → Ω) (δ : C.F → C.F) (hδ : IsDerivationLiftToFunctions C L D δ) (V : C.CurvePlace₂) (x y : C.F)
    (hx : IsIntegralWithDerivative C L δ V x) (hy : IsIntegralWithDerivative C L δ V y) : IsIntegralWithDerivative C L δ V (x * y) :=
  ⟨(C.FunctionSubfieldOver L).mul_mem hx.1 hy.1, V.1.mul_mem _ _ hx.2.1 hy.2.1, by
    rw [(hδ.1 _ hx.1 _ hy.1).2.2]
    exact V.1.add_mem _ _ (V.1.mul_mem _ _ hx.2.1 hy.2.2) (V.1.mul_mem _ _ hy.2.1 hx.2.2)⟩

theorem isIntegralWithDerivative_smul {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) (D : Ω → Ω) (δ : C.F → C.F) (hδ : IsDerivationLiftToFunctions C L D δ) (V : C.CurvePlace₂) (ℓ : Ω)
    (hℓ : ℓ ∈ L) (x : C.F) (hx : IsIntegralWithDerivative C L δ V x) : IsIntegralWithDerivative C L δ V (ℓ • x) := by
  have := sum_smul_mem_and_lift_mem_place C L D δ hδ V {x} (fun _ => ⟨ℓ, hℓ⟩) (fun y hy => by
    rw [Finset.mem_singleton] at hy; subst hy; exact hx)
  simpa [IsIntegralWithDerivative] using this

theorem isIntegralWithDerivative_zero {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) (D : Ω → Ω) (δ : C.F → C.F) (hδ : IsDerivationLiftToFunctions C L D δ) (V : C.CurvePlace₂) :
    IsIntegralWithDerivative C L δ V 0 := by
  have := sum_smul_mem_and_lift_mem_place C L D δ hδ V ∅ (fun _ => 0) (by simp)
  simpa [IsIntegralWithDerivative] using this

end PadicSections.G.Mv
