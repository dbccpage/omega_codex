import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem mem_topologicalClosure_closure_iff_fixes {F E : Type} [Field F] [Field E] [Algebra F E] [IsGalois F E]
    (U : Set (E ≃ₐ[F] E)) (σ : E ≃ₐ[F] E) :
    σ ∈ (Subgroup.closure U).topologicalClosure ↔ ∀ x : E, (∀ τ ∈ U, τ x = x) → σ x = x := by
  set G := Subgroup.closure U with hG
  have hfix : ∀ x : E, x ∈ IntermediateField.fixedField G ↔ ∀ τ ∈ U, τ x = x := by
    intro x
    rw [IntermediateField.mem_fixedField_iff]
    refine ⟨fun h τ hτ => h τ (Subgroup.subset_closure hτ), fun h τ hτ => ?_⟩
    have : G ≤ MulAction.stabilizer (E ≃ₐ[F] E) x :=
      (Subgroup.closure_le _).2 fun τ hτ => by
        simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
        exact h τ hτ
    have h2 := this hτ
    simpa [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] using h2
  have hcl : G.topologicalClosure = (IntermediateField.fixedField G).fixingSubgroup := by
    apply le_antisymm
    · exact G.topologicalClosure_minimal ((IntermediateField.le_iff_le G _).1 le_rfl)
        (InfiniteGalois.fixingSubgroup_isClosed _)
    · have h2 := InfiniteGalois.fixingSubgroup_fixedField
        (⟨G.topologicalClosure, G.isClosed_topologicalClosure⟩ : ClosedSubgroup (E ≃ₐ[F] E))
      change _ ≤ (⟨G.topologicalClosure, G.isClosed_topologicalClosure⟩ :
        ClosedSubgroup (E ≃ₐ[F] E)).1
      rw [← h2]
      intro τ hτ
      rw [IntermediateField.mem_fixingSubgroup_iff] at hτ ⊢
      intro x hx
      refine hτ x ?_
      rw [IntermediateField.mem_fixedField_iff] at hx ⊢
      exact fun ρ hρ => hx ρ (G.le_topologicalClosure hρ)
  rw [hcl, IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h x hx => h x ((hfix x).2 hx), fun h x hx => h x ((hfix x).1 hx)⟩

end G
end PadicSections

end
