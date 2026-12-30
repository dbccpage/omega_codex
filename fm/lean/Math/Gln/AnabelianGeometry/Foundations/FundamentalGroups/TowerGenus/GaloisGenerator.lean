import Mathlib

namespace PadicSections
namespace G

def ptTwGenusUpB_alg {L T : Type} [Field L] [Field T] [Algebra L T]
    {E F : IntermediateField L T} (h : E ≤ F) : Algebra E F :=
  (IntermediateField.inclusion h).toRingHom.toAlgebra

theorem ptTwGenusUpB_map {L T : Type} [Field L] [Field T] [Algebra L T]
    {E F : IntermediateField L T} (h : E ≤ F) (x : E) :
    ((@algebraMap E F _ _ (ptTwGenusUpB_alg h) x : F) : T) = x := rfl

theorem ptTwGenusUpB_tower {L T : Type} [Field L] [Field T] [Algebra L T]
    {E F : IntermediateField L T} (h : E ≤ F) :
    @IsScalarTower L E F _ (ptTwGenusUpB_alg h).toSMul _ := by
  letI := ptTwGenusUpB_alg h
  exact IsScalarTower.of_algebraMap_eq fun x => Subtype.ext (by rw [ptTwGenusUpB_map]; rfl)

theorem ptTwGenusUpB_adj {L T : Type} [Field L] [Field T] [Algebra L T]
    {E F : IntermediateField L T} (h : E ≤ F) (y : T) (hyF : y ∈ F)
    (hF : F ≤ IntermediateField.adjoin L ((E : Set T) ∪ {y})) :
    letI := ptTwGenusUpB_alg h
    IntermediateField.adjoin E {(⟨y, hyF⟩ : F)} = ⊤ := by
  letI := ptTwGenusUpB_alg h
  haveI := ptTwGenusUpB_tower h
  have hMN : IntermediateField.adjoin L ((E : Set T) ∪ {y}) ≤
      ((IntermediateField.adjoin E {(⟨y, hyF⟩ : F)}).restrictScalars L).map F.val := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (hx | hx)
    · rw [SetLike.mem_coe, IntermediateField.mem_map]
      refine ⟨algebraMap E F ⟨x, hx⟩, ?_, ptTwGenusUpB_map h ⟨x, hx⟩⟩
      rw [IntermediateField.mem_restrictScalars]
      exact IntermediateField.algebraMap_mem _ _
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [SetLike.mem_coe, IntermediateField.mem_map]
      refine ⟨⟨x, hyF⟩, ?_, rfl⟩
      rw [IntermediateField.mem_restrictScalars]
      exact IntermediateField.mem_adjoin_simple_self _ _
  rw [eq_top_iff]
  intro z _
  have hz := hMN (hF z.2)
  rw [IntermediateField.mem_map] at hz
  obtain ⟨w, hw, hwz⟩ := hz
  rw [IntermediateField.mem_restrictScalars] at hw
  have : w = z := Subtype.ext hwz
  rw [← this]
  exact hw

theorem ptTwGenusUpB_le {L T : Type} [Field L] [Field T] [Algebra L T]
    {R H : Subgroup (T ≃ₐ[L] T)} (hle : H ≤ R) :
    IntermediateField.fixedField R ≤ IntermediateField.fixedField H := by
  intro x hx
  rw [IntermediateField.mem_fixedField_iff] at hx ⊢
  exact fun σ hσ => hx σ (hle hσ)

theorem ptTwGenusUpB_gal {L T : Type} [Field L] [Field T] [Algebra L T] [IsGalois L T]
    {R H : Subgroup (T ≃ₐ[L] T)} (hRc : IsClosed (R : Set (T ≃ₐ[L] T)))
    (y : T) (hfix : ∀ σ ∈ R, σ y = y → σ ∈ H) :
    IntermediateField.fixedField H ≤
      IntermediateField.adjoin L ((IntermediateField.fixedField R : Set T) ∪ {y}) := by
  have hR : (IntermediateField.fixedField R).fixingSubgroup = R :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨R, hRc⟩
  have hMH : (IntermediateField.adjoin L
      ((IntermediateField.fixedField R : Set T) ∪ {y})).fixingSubgroup ≤ H := by
    intro σ hσ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
    have hσR : σ ∈ R := by
      rw [← hR, IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      exact hσ x (IntermediateField.subset_adjoin L _ (Or.inl hx))
    exact hfix σ hσR (hσ y (IntermediateField.subset_adjoin L _ (Or.inr rfl)))
  intro x hx
  rw [← InfiniteGalois.fixedField_fixingSubgroup (IntermediateField.adjoin L
      ((IntermediateField.fixedField R : Set T) ∪ {y})), IntermediateField.mem_fixedField_iff]
  intro σ hσ
  exact (IntermediateField.mem_fixedField_iff _ _).1 hx σ (hMH hσ)

end G
end PadicSections
