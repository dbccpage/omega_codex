import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.FiniteExtension
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.GeometricInstance
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.Residues.RiemannRochForForms

noncomputable section

namespace PadicSections
namespace G

open B

theorem towerLayerField_finiteDimensional {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l : ℕ} {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) : FiniteDimensional L (towerLayerField H) := by
  have : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
  have hle : H ≤ (IntermediateField.fixedField H).fixingSubgroup :=
    (IntermediateField.le_iff_le H (IntermediateField.fixedField H)).1 le_rfl
  have hO : IsOpen ((IntermediateField.fixedField H).fixingSubgroup :
      Set (towerGaloisGroup₂ k L A l S)) := Subgroup.isOpen_mono hle hH
  exact (InfiniteGalois.isOpen_iff_finite (IntermediateField.fixedField H)).1 hO

theorem ptFun_holds : LayerIsFunctionField := by
  intro k L A _ _ _ _ _ l S hS H hH
  letI := layerConstantAlgebra H
  have : IsScalarTower k L (towerLayerField H) := IsScalarTower.of_algebraMap_eq' rfl
  have : IsAlgClosed k := hS.1
  have := towerLayerField_finiteDimensional H hH
  have hF : IsFunField k (towerLayerField H) := isFunField_of_finiteDimensional₅ (F := L) hS.2.2.1
  obtain ⟨g, hg⟩ := PadicSections.K.exists_isGenus_of_isFunField k (towerLayerField H) hF
  exact ⟨hF, g, hg, fun g' hg' => PadicSections.Z.isGenus_unique₁₆ hg' hg⟩

end G
end PadicSections
