import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.Analysis.Complex.Basic
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Classical
namespace ArtinGaloisProofs.IntegralCellResolution

def cst {α β : Type} (f : α → β →₀ ℤ) (a : α) : β →₀ ℂ := (f a).mapRange (Int.cast : ℤ → ℂ) Int.cast_zero

theorem ladder {α β : Type} (f : α → β →₀ ℤ) :
    (Finsupp.linearCombination ℂ (cst f)).restrictScalars ℤ ∘ₗ
        (TensorProduct.finsuppScalarRight ℤ ℤ ℂ α).toLinearMap =
      (TensorProduct.finsuppScalarRight ℤ ℤ ℂ β).toLinearMap ∘ₗ (Finsupp.linearCombination ℤ f).lTensor ℂ := by
  apply TensorProduct.ext'
  intro c y
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.tmul_add, map_add] at hx hy ⊢
    rw [hx, hy]
  | single a n =>
    ext b
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe]
    rw [TensorProduct.finsuppScalarRight_apply_tmul, Finsupp.sum_single_index (by simp), Finsupp.linearCombination_single]
    simp [cst, TensorProduct.finsuppScalarRight_apply_tmul_apply, Finsupp.linearCombination_single]
    ring

instance flatC : Module.Flat ℤ ℂ := inferInstance

theorem transfer {ι κ μ : Type} (f : ι → κ →₀ ℤ) (g : κ → μ →₀ ℤ)
    (h : Function.Exact (Finsupp.linearCombination ℤ f) (Finsupp.linearCombination ℤ g)) :
    Function.Exact (Finsupp.linearCombination ℂ (cst f)) (Finsupp.linearCombination ℂ (cst g)) := by
  have h2 := Module.Flat.lTensor_exact ℂ h
  have h3 := (Function.Exact.iff_of_ladder_linearEquiv (ladder f) (ladder g)).2 h2
  exact h3

end ArtinGaloisProofs.IntegralCellResolution
