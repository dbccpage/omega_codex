import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceEquivariance.GaloisAdeleRelation
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismAction.PushforwardDimension

open Classical

namespace PadicSections.G.Mv

open PadicSections.G PadicSections.G.ThetaVarieties

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem lift_mem_functionsOver {C : Cv K Ω} (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) {L L' : IntermediateField K Ω}
    (hLL : ∀ a ∈ L, σ a ∈ L') {f : C.F} (hf : f ∈ C.FunctionSubfieldOver L) : (C.lift σ).σ f ∈ C.FunctionSubfieldOver L' := by
  have hle : C.FunctionSubfieldOver L ≤ (C.FunctionSubfieldOver L').comap (C.lift σ).σ.toRingHom := by
    refine Subfield.closure_le.2 ?_
    rintro x (hx | ⟨a, ha, rfl⟩)
    · show (C.lift σ).σ x ∈ C.FunctionSubfieldOver L'
      rw [GaloisActionLift.lift_F0 C hC σ hx]
      exact Subfield.subset_closure (Or.inl hx)
    · show (C.lift σ).σ (algebraMap Ω C.F a) ∈ C.FunctionSubfieldOver L'
      rw [GaloisActionLift.lift_alg C hC σ]
      exact Subfield.subset_closure (Or.inr ⟨σ a, hLL a ha, rfl⟩)
  exact hle hf

theorem lift_symm_mem_functionsOver {C : Cv K Ω} (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) {L L' : IntermediateField K Ω}
    (hLL : ∀ a ∈ L', σ.symm a ∈ L) {f : C.F} (hf : f ∈ C.FunctionSubfieldOver L') :
    (C.lift σ).σ.symm f ∈ C.FunctionSubfieldOver L := by
  have hle : C.FunctionSubfieldOver L' ≤ (C.FunctionSubfieldOver L).comap (C.lift σ).σ.symm.toRingHom := by
    refine Subfield.closure_le.2 ?_
    rintro x (hx | ⟨a, ha, rfl⟩)
    · show (C.lift σ).σ.symm x ∈ C.FunctionSubfieldOver L
      rw [GaloisActionLift.lift_symm_F0 C hC σ hx]
      exact Subfield.subset_closure (Or.inl hx)
    · show (C.lift σ).σ.symm (algebraMap Ω C.F a) ∈ C.FunctionSubfieldOver L
      rw [GaloisActionLift.lift_symm_alg C hC σ]
      exact Subfield.subset_closure (Or.inr ⟨σ.symm a, hLL a ha, rfl⟩)
  exact hle hf

theorem pointField_galoisConj {C : Cv K Ω} (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ c ∈ k0 K k Ω, σ c = c)
    (P : C.CurvePlace₂) : C.ptF (k0 K k Ω) (C.gp σ P) = (C.ptF (k0 K k Ω) P).map (σ : Ω →ₐ[K] Ω) := by
  unfold Cv.ptF
  rw [IntermediateField.adjoin_map, Set.image_union]
  congr 1
  congr 1
  · ext a
    constructor
    · intro ha; exact ⟨a, ha, hσ a ha⟩
    · rintro ⟨c, hc, rfl⟩; change σ c ∈ k0 K k Ω; rw [hσ c hc]; exact hc
  · ext a
    constructor
    · rintro ⟨f, hf, hfP, rfl⟩
      exact ⟨_, ⟨f, hf, (mem_galoisConj_place_iff_of_rational hC σ hσ P hf).1 hfP, rfl⟩,
        (value_galoisConj_place hC σ hσ P hf).symm⟩
    · rintro ⟨b, ⟨f, hf, hfP, rfl⟩, rfl⟩
      exact ⟨f, hf, (mem_galoisConj_place_iff_of_rational hC σ hσ P hf).2 hfP, (value_galoisConj_place hC σ hσ P hf).symm⟩

end PadicSections.G.Mv
