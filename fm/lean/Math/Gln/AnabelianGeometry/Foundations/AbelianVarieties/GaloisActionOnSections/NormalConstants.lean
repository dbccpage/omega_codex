import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.Specialization

namespace PadicSections.G.ConstantFieldNormal

open PadicSections.G.ThetaVarieties

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem k0_normal (hk : IsAlgClosure K k) : Normal K (k0 K k Ω) := by
  let f := IsScalarTower.toAlgHom K k Ω
  have e : k ≃ₐ[K] f.fieldRange := AlgEquiv.ofInjectiveField f
  exact Normal.of_algEquiv e

theorem k0_map (hk : IsAlgClosure K k) (σ : Ω ≃ₐ[K] Ω) {c : Ω} (hc : c ∈ k0 K k Ω) :
    σ c ∈ k0 K k Ω := by
  haveI := k0_normal (Ω := Ω) hk
  have h := AlgHom.fieldRange_of_normal (E := k0 K k Ω) ((σ : Ω →ₐ[K] Ω).comp (k0 K k Ω).val)
  rw [← h]
  exact ⟨⟨c, hc⟩, rfl⟩

end PadicSections.G.ConstantFieldNormal
