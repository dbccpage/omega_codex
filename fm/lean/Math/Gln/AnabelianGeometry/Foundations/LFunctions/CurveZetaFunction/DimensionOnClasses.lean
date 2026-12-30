import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeRationality.Defs
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.RiemannRochCardinality

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem mem_riemannRochSpace_add_principal_iff (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t)
    (hd : ∀ a : K, a ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K a D) {f : K} (hf : f ≠ 0)
    {F : B.HDiv ka K} (hF : B.IsDivOf ka K f F) (D : B.HDiv ka K) (a : K) :
    a ∈ B.LSp (D + F) ↔ a * f ∈ B.LSp D := by
  by_cases ha : a = 0
  · subst ha; simp only [zero_mul]; exact ⟨fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _⟩
  have h1 := isDivOf_chosenDivisor hd ha
  rw [mem_riemannRochSpace_iff_inL₄, mem_riemannRochSpace_iff_inL₄, inL_iff_nonneg_add hu h1, inL_iff_nonneg_add hu (isDivOf_mul₁₀ h1 hF)]
  rw [add_comm D F, ← add_assoc]

def riemannRochSpaceMulEquiv (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t)
    (hd : ∀ a : K, a ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K a D) {f : K} (hf : f ≠ 0)
    {F : B.HDiv ka K} (hF : B.IsDivOf ka K f F) (D : B.HDiv ka K) :
    B.LSp (D + F) ≃ₗ[ka] B.LSp D where
  toFun a := ⟨(a : K) * f, (mem_riemannRochSpace_add_principal_iff hu hd hf hF D a).1 a.2⟩
  invFun b := ⟨(b : K) * f⁻¹, (mem_riemannRochSpace_add_principal_iff hu hd hf hF D _).2 (by
    rw [mul_assoc, inv_mul_cancel₀ hf, mul_one]; exact b.2)⟩
  map_add' a b := by ext; simp [add_mul]
  map_smul' c a := by ext; simp [smul_mul_assoc]
  left_inv a := by ext; simp [mul_assoc, mul_inv_cancel₀ hf]
  right_inv b := by ext; simp [mul_assoc, inv_mul_cancel₀ hf]

theorem finrank_riemannRochSpace_add_principal₂ (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t)
    (hd : ∀ a : K, a ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K a D) {F : B.HDiv ka K}
    (hP : F ∈ B.Prin ka K) (D : B.HDiv ka K) :
    Module.finrank ka (B.LSp (D + F)) = Module.finrank ka (B.LSp D) := by
  obtain ⟨f, hf, hF⟩ := hP
  exact (riemannRochSpaceMulEquiv hu hd hf hF D).finrank_eq

end FunctionFieldLFunctionRoots
end G
end PadicSections
