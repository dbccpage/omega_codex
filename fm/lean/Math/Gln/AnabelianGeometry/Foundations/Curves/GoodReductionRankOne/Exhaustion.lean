import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.LayerStatements

noncomputable section

namespace PadicSections
namespace G

open B

theorem towerExhaustedByFiniteLayers_holds : TowerExhaustedByFiniteLayers := by
  intro k L A _ _ _ _ _ l S x
  have hx : (x : A) ∈ twT k L A l S := x.2
  unfold twT at hx
  obtain ⟨s, hs⟩ := IntermediateField.exists_finset_of_mem_iSup hx
  let t : s → IntermediateField L A := fun i => i.1.1
  have : ∀ i, FiniteDimensional L (t i) := fun i => i.1.2.1
  have : ∀ i, IsGalois L (t i) := fun i => i.1.2.2.1
  have : ∀ i, Normal L (t i) := fun i => inferInstance
  have : ∀ i, Algebra.IsSeparable L (t i) := fun i => inferInstance
  let E : IntermediateField L A := ⨆ i, t i
  have : FiniteDimensional L E := IntermediateField.finiteDimensional_iSup_of_finite
  have : Normal L E := IntermediateField.normal_iSup L A t
  have : Algebra.IsSeparable L E := IntermediateField.isSeparable_iSup L A
  have : IsGalois L E := ⟨⟩
  have hxE : (x : A) ∈ E := (iSup₂_le fun i hi => le_iSup t ⟨i, hi⟩) hs
  have hEM : E ≤ twT k L A l S := by
    refine iSup_le fun i => ?_
    unfold twT
    exact le_iSup_of_le i.1 (le_refl _)
  refine ⟨IntermediateField.restrict hEM, ⟨?_, ?_⟩, (IntermediateField.mem_restrict hEM x).2 hxE⟩
  · exact (IntermediateField.restrictAlgEquiv hEM).toLinearEquiv.finiteDimensional
  · exact IsGalois.of_algEquiv (IntermediateField.restrictAlgEquiv hEM)

end G
end PadicSections
