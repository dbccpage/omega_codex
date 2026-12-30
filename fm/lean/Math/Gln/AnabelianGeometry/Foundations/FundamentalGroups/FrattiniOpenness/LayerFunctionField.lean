import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.StabiliserMatching.LayerStatements
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.TowerGalois
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.FiniteExtension
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.FieldTransport.FunctionField
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace OpenSubgroupFixedField₂

open B

theorem layerIsFunctionField₂_of : LayerGenusAndTorsion.LayerIsFunctionField₂ := by
  intro k L A _ _ _ _ _ l hk hL hA hLA H hH
  haveI : IsGalois L (maximalProLExtension k L A l) := twT_isGalois k L A l Set.univ
  set E := IntermediateField.fixedField H with hEdef
  have hcl : IsClosed (H : Set (fullTowerGaloisGroup k L A l)) := Subgroup.isClosed_of_isOpen H hH
  have hfix : E.fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, hcl⟩
  haveI hfd : FiniteDimensional L E := by
    refine (InfiniteGalois.isOpen_iff_finite E).1 ?_
    rw [hfix]; exact hH
  letI : Algebra k E := ((algebraMap L E).comp (algebraMap k L)).toAlgebra
  haveI : IsScalarTower k L E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hE : IsFunField k E := isFunField_of_finiteDimensional₅ hL
  let f : k →+* E := (algebraMap L E).comp (algebraMap k L)
  let eK : k ≃+* fullTowerLayerConstants E := RingEquiv.ofBijective f.rangeRestrictField f.rangeRestrictField_bijective
  have hE' : IsFunField (fullTowerLayerConstants E) E :=
    UnivA.isFunField_transfer eK (RingEquiv.refl E) (fun c => rfl) hE
  haveI : IsAlgClosed k := hk
  haveI : IsAlgClosed (fullTowerLayerConstants E) := IsAlgClosed.of_ringEquiv k _ eK
  obtain ⟨g, hg⟩ := (PadicSections.V.CBaseT_base (fullTowerLayerConstants E) E hE').1
  exact ⟨hE', (g : ℤ), by positivity, hg⟩

end OpenSubgroupFixedField₂
end G
end PadicSections

end
