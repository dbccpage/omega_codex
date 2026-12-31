import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerRestriction.Transport

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

attribute [local instance] layerConstantAlgebra layerAmbientAlgebra
attribute [local instance high] layerTowerAlgebra

variable (H : Subgroup (towerGaloisGroup₂ k L A l S))

def autOfLayerTowerAut (hL : layerTowerEq H)
    (σ : twT k (towerLayerField H) A l (layerPlaces₂ H) ≃ₐ[towerLayerField H] twT k (towerLayerField H) A l (layerPlaces₂ H)) :
    towerGaloisGroup₂ k L A l S :=
  AlgEquiv.ofRingEquiv (f := (layerTowerEquiv H hL).symm.trans (σ.toRingEquiv.trans (layerTowerEquiv H hL)))
    (fun x => by
      have hx : (layerTowerEquiv H hL).symm (algebraMap L (twT k L A l S) x) =
          algebraMap (towerLayerField H) _ (algebraMap L (towerLayerField H) x) := by
        apply Subtype.ext
        rw [layerTowerEquiv_symm_coe, coe_algebraMap_layer_tower, coe_algebraMap_towerLayerField]
      rw [RingEquiv.trans_apply, RingEquiv.trans_apply, hx, AlgEquiv.coe_ringEquiv, σ.commutes, layerTowerEquiv_alg, coe_algebraMap_towerLayerField])

theorem autOfLayerTowerAut_coe (hL : layerTowerEq H)
    (σ : twT k (towerLayerField H) A l (layerPlaces₂ H) ≃ₐ[towerLayerField H] twT k (towerLayerField H) A l (layerPlaces₂ H)) (z : twT k L A l S) :
    autOfLayerTowerAut H hL σ z = layerTowerEquiv H hL (σ ((layerTowerEquiv H hL).symm z)) := by
  rw [autOfLayerTowerAut, AlgEquiv.ofRingEquiv_apply, RingEquiv.trans_apply, RingEquiv.trans_apply,
    AlgEquiv.coe_ringEquiv]

theorem autOfLayerTowerAut_mem (hL : layerTowerEq H) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S)))
    (σ : twT k (towerLayerField H) A l (layerPlaces₂ H) ≃ₐ[towerLayerField H] twT k (towerLayerField H) A l (layerPlaces₂ H)) :
    autOfLayerTowerAut H hL σ ∈ H := by
  haveI : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
  have hcl : IsClosed (H : Set (towerGaloisGroup₂ k L A l S)) := Subgroup.isClosed_of_isOpen H hH
  have h2 := InfiniteGalois.fixingSubgroup_fixedField (⟨H, hcl⟩ : ClosedSubgroup (towerGaloisGroup₂ k L A l S))
  change autOfLayerTowerAut H hL σ ∈ (⟨H, hcl⟩ : ClosedSubgroup (towerGaloisGroup₂ k L A l S)).1
  rw [← h2, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have he : (layerTowerEquiv H hL).symm x = algebraMap (towerLayerField H) _ (⟨x, hx⟩ : towerLayerField H) := by
    apply Subtype.ext
    rw [layerTowerEquiv_symm_coe, coe_algebraMap_layer_tower]
  rw [autOfLayerTowerAut_coe, he, σ.commutes, layerTowerEquiv_alg]

theorem layerTowerAction_surjective (hL : layerTowerEq H) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) :
    Function.Surjective (layerTowerAction H hL) := by
  intro σ
  refine ⟨⟨autOfLayerTowerAut H hL σ, autOfLayerTowerAut_mem H hL hH σ⟩, ?_⟩
  refine AlgEquiv.ext fun y => Subtype.ext ?_
  rw [layerTowerAction_coe]
  change ((autOfLayerTowerAut H hL σ (layerTowerEquiv H hL y) : twT k L A l S) : A) = _
  rw [autOfLayerTowerAut_coe, RingEquiv.symm_apply_apply, layerTowerEquiv_coe]

end G
end PadicSections

end
