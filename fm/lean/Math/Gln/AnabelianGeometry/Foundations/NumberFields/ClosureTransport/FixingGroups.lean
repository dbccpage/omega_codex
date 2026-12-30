import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.ClosureTransport.ContinuousConjugation
noncomputable section
open Classical
namespace PadicSections.G.RationalClosureTransport

variable {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [Algebra ℚ Ω₁] [Algebra ℚ Ω₂]

theorem ac_apply (e : Ω₂ ≃ₐ[ℚ] Ω₁) (σ : Ω₂ ≃ₐ[ℚ] Ω₂) (x : Ω₁) :
    AlgEquiv.autCongr e σ x = e (σ (e.symm x)) := rfl

theorem ac_mem (e : Ω₂ ≃ₐ[ℚ] Ω₁) (K : IntermediateField ℚ Ω₂) (σ : K.fixingSubgroup) :
    AlgEquiv.autCongr e σ.1 ∈ (K.map (e : Ω₂ →ₐ[ℚ] Ω₁)).fixingSubgroup := by
  rintro ⟨y, z, hz, rfl⟩
  change e (σ.1 (e.symm (e z))) = e z
  rw [AlgEquiv.symm_apply_apply]
  exact congrArg e (σ.2 ⟨z, hz⟩)

theorem ac_mem' (e : Ω₂ ≃ₐ[ℚ] Ω₁) (K : IntermediateField ℚ Ω₂)
    (τ : (K.map (e : Ω₂ →ₐ[ℚ] Ω₁)).fixingSubgroup) :
    AlgEquiv.autCongr e.symm τ.1 ∈ K.fixingSubgroup := by
  rintro ⟨z, hz⟩
  change e.symm (τ.1 (e.symm.symm z)) = z
  have h := τ.2 ⟨e z, z, hz, rfl⟩
  change τ.1 (e z) = e z at h
  rw [AlgEquiv.symm_symm, h, AlgEquiv.symm_apply_apply]

def cg (e : Ω₂ ≃ₐ[ℚ] Ω₁) (K : IntermediateField ℚ Ω₂) :
    K.fixingSubgroup ≃* (K.map (e : Ω₂ →ₐ[ℚ] Ω₁)).fixingSubgroup where
  toFun σ := ⟨_, ac_mem e K σ⟩
  invFun τ := ⟨_, ac_mem' e K τ⟩
  left_inv σ := by ext x; simp [AlgEquiv.autCongr_apply]
  right_inv τ := by ext x; simp [AlgEquiv.autCongr_apply]
  map_mul' σ τ := by ext x; simp [AlgEquiv.autCongr_apply]

theorem cg_apply (e : Ω₂ ≃ₐ[ℚ] Ω₁) (K : IntermediateField ℚ Ω₂) (σ : K.fixingSubgroup) (x : Ω₁) :
    (cg e K σ).1 x = e (σ.1 (e.symm x)) := rfl

theorem cg_symm_apply (e : Ω₂ ≃ₐ[ℚ] Ω₁) (K : IntermediateField ℚ Ω₂)
    (τ : (K.map (e : Ω₂ →ₐ[ℚ] Ω₁)).fixingSubgroup) (x : Ω₂) :
    ((cg e K).symm τ).1 x = e.symm (τ.1 (e x)) := rfl

theorem cg_symm_cont (e : Ω₂ ≃ₐ[ℚ] Ω₁) (K : IntermediateField ℚ Ω₂) :
    Continuous (cg e K).symm :=
  ((autCongr_cont e.symm).comp continuous_subtype_val).subtype_mk _

end PadicSections.G.RationalClosureTransport
