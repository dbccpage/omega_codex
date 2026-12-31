import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.PlaceStatements
import Gln.AnabelianGeometry.Foundations.FieldTheory.SubgroupCorrespondence.FixedFieldDegree
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity

noncomputable section

namespace PadicSections
namespace G

theorem tTransLeaf : TTransLeaf := by
  intro ka K _ _ _ _ l _ H hH V W hVW
  haveI : IsGalois K (M ka K l) := ksGalois l ka K
  set S : Subgroup (Gal ka K l) := H ⊓ Delta ka K l with hSdef
  have hSc : IsClosed (S : Set (Gal ka K l)) := by
    rw [hSdef, Subgroup.coe_inf]
    exact (Subgroup.isClosed_of_isOpen H hH).inter isClosed_geometricSubgroup₃
  haveI : IsGalois (FixedFieldInfDelta H) (M ka K l) := IsGalois.tower_top_of_isGalois K (FixedFieldInfDelta H) (M ka K l)
  have htr : ∀ a : FixedFieldInfDelta H, algebraMap (FixedFieldInfDelta H) (M ka K l) a ∈ V ↔
      algebraMap (FixedFieldInfDelta H) (M ka K l) a ∈ W := by
    intro a
    have h1 : a ∈ restrictValuationSubring (FixedFieldInfDelta H) V ↔ a ∈ restrictValuationSubring (FixedFieldInfDelta H) W := by rw [hVW]
    exact h1
  obtain ⟨σ, hσ⟩ := PadicSections.K.S3ValT.main (FixedFieldInfDelta H) (M ka K l) inferInstance V W htr
  let g : Gal ka K l := σ.restrictScalars K
  have hg : g ∈ (Fix S).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact σ.commutes ⟨x, hx⟩
  rw [fixingSubgroup_fixedField_of_isClosed S hSc] at hg
  refine ⟨g, hg, ?_⟩
  ext x
  show g.symm x ∈ V ↔ x ∈ W
  rw [← hσ]
  have : σ (g.symm x) = x := g.apply_symm_apply x
  rw [this]

end G
end PadicSections

end
