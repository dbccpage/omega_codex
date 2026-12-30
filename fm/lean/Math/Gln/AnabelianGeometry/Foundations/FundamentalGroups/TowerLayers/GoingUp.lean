import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.GoingUpGeneral
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.Main

noncomputable section

namespace PadicSections
namespace G

open B

theorem finiteDimensional_fixedField_of_isOpen {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l : ℕ} {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) : FiniteDimensional L (towerLayerField H) := by
  have := isGalois_proLTower k L A l S
  have hc : IsClosed (H : Set (towerGaloisGroup₂ k L A l S)) := Subgroup.isClosed_of_isOpen H hH
  have h := InfiniteGalois.fixingSubgroup_fixedField ⟨H, hc⟩
  apply (InfiniteGalois.isOpen_iff_finite (IntermediateField.fixedField H)).mp
  have : (IntermediateField.fixedField H).fixingSubgroup = H := h
  have e : (IntermediateField.fixedField H).fixingSubgroup.carrier =
      (H : Set (towerGaloisGroup₂ k L A l S)) := by
    rw [this]; rfl
  rw [e]
  exact hH

set_option synthInstance.maxHeartbeats 200000 in
theorem proLTower_going_up : ProLTowerGoingUp := by
  intro k L A _ _ _ _ _ l S hb H hH
  letI := layerConstantAlgebra H
  letI := layerAmbientAlgebra H
  intro E hfd hgal ha hu
  haveI : FiniteDimensional L (towerLayerField H) := finiteDimensional_fixedField_of_isOpen H hH
  let F : IntermediateField L A := (IntermediateField.fixedField H).map (twT k L A l S).val
  haveI : FiniteDimensional L F :=
    LinearEquiv.finiteDimensional (IntermediateField.equivMap _ _).toLinearEquiv
  have hF : ∀ x : towerLayerField H, algebraMap (towerLayerField H) A x ∈ F := fun x => ⟨(x : twT k L A l S), x.2, rfl⟩
  have hFs : ∀ y ∈ F, ∃ x : towerLayerField H, algebraMap (towerLayerField H) A x = y := by
    rintro y ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩
  have hET : E ≤ twT k L A l S := fun y hy => mem_proLTower_of_unramified_galois l S E ⟨hfd, hgal, ha, hu⟩ y hy
  have hFT : F ≤ twT k L A l S := by
    rintro y ⟨z, _, rfl⟩
    exact z.2
  haveI := hfd
  haveI : FiniteDimensional L (E ⊔ F : IntermediateField L A) :=
    IntermediateField.finiteDimensional_sup E F
  have hMu := ((towerUnramifiedOutside_holds k L A l S hb).1 (E ⊔ F) (sup_le hET hFT) inferInstance).1
  exact mem_proLTower_going_up_general l hb.2.2.2.2.1 (fun y => rfl) (fun c => rfl) S (layerPlaces₂ H) (fun V hV => hV)
    F hF hFs E ⟨hfd, hgal, ha, hu⟩ hMu

end G
end PadicSections

end
