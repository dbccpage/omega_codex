import Mathlib
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.UnitaryCountDimensionReduction

structure IsProductDecomposition₃ {G Γ₁ : Type} [Group G] [Group Γ₁] (j : Γ₁ →* G) (i : G →* Γ₁) (T : Subgroup G) : Prop where
  ij : ∀ x, i (j x) = x
  dec : ∀ g, ∃ h ∈ T, g = j (i g) * h
  comm : ∀ x, ∀ h ∈ T, j x * h = h * j x
  iT : ∀ g ∈ T, i g = 1

section
variable {G Γ₁ : Type} [Group G] [Group Γ₁] {j : Γ₁ →* G} {i : G →* Γ₁} {T : Subgroup G}

def IsProductDecomposition₃.Φ (D : IsProductDecomposition₃ j i T) : Γ₁ × T →* G where
  toFun x := j x.1 * x.2
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Subgroup.coe_mul]
    rw [mul_assoc, mul_assoc, ← mul_assoc (x.2 : G), ← D.comm y.1 x.2 x.2.2, mul_assoc]

variable (D : IsProductDecomposition₃ j i T)

theorem IsProductDecomposition₃.Φ_apply (x : Γ₁ × T) : D.Φ x = j x.1 * x.2 := rfl

theorem IsProductDecomposition₃.i_Φ (x : Γ₁ × T) : i (D.Φ x) = x.1 := by
  rw [IsProductDecomposition₃.Φ_apply, map_mul, D.ij, D.iT _ x.2.2, mul_one]

theorem IsProductDecomposition₃.Φ_bij : Function.Bijective D.Φ := by
  refine ⟨fun x y h => ?_, fun g => ?_⟩
  · have h1 : x.1 = y.1 := by rw [← D.i_Φ x, ← D.i_Φ y, h]
    have h2 : (x.2 : G) = y.2 := by
      have := h; rw [IsProductDecomposition₃.Φ_apply, IsProductDecomposition₃.Φ_apply, h1] at this; exact mul_left_cancel this
    exact Prod.ext h1 (Subtype.ext h2)
  · obtain ⟨h, hT, e⟩ := D.dec g
    exact ⟨(i g, ⟨h, hT⟩), e.symm⟩

def IsProductDecomposition₃.e : Γ₁ × T ≃* G := MulEquiv.ofBijective D.Φ D.Φ_bij

theorem IsProductDecomposition₃.e_apply (x : Γ₁ × T) : D.e x = j x.1 * x.2 := rfl
end

end ArtinGaloisProofs.UnitaryCountDimensionReduction
