import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerRestriction.InertiaStatement

noncomputable section

namespace PadicSections
namespace G

open B

section LayerPlaceCorrespondence

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

attribute [local instance] layerConstantAlgebra layerAmbientAlgebra
attribute [local instance high] layerTowerAlgebra

variable (H : Subgroup (towerGaloisGroup₂ k L A l S))

theorem layerTowerEquiv_layerTowerAction (hL : layerTowerEq H) (g : H) (a : twT k (towerLayerField H) A l (layerPlaces₂ H)) :
    layerTowerEquiv H hL (layerTowerAction H hL g a) = (g : towerGaloisGroup₂ k L A l S) (layerTowerEquiv H hL a) := by
  apply Subtype.ext
  rw [layerTowerEquiv_coe, layerTowerAction_coe]

theorem layerTowerEquiv_algebraMap_base (hL : layerTowerEq H) (x : L) :
    layerTowerEquiv H hL (algebraMap (towerLayerField H) (twT k (towerLayerField H) A l (layerPlaces₂ H)) (algebraMap L (towerLayerField H) x)) =
      algebraMap L (twT k L A l S) x := by
  rw [layerTowerEquiv_alg, coe_algebraMap_towerLayerField]

theorem algebraMap_constant_layer_eq (c : k) :
    algebraMap k (towerLayerField H) c = algebraMap L (towerLayerField H) (algebraMap k L c) := rfl

def placeToLayerTower (hL : layerTowerEq H) (W : towerPlace k L A l S) : towerPlace k (towerLayerField H) A l (layerPlaces₂ H) :=
  ⟨W.1.comap (layerTowerEquiv H hL).toRingHom, fun h => W.2.1 (by
      ext b
      refine ⟨fun _ => ValuationSubring.mem_top _, fun _ => ?_⟩
      have hb : (layerTowerEquiv H hL).symm b ∈ W.1.comap (layerTowerEquiv H hL).toRingHom := by
        rw [h]; exact ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap] at hb
      simpa using hb),
    fun c => by
      rw [ValuationSubring.mem_comap, algebraMap_constant_layer_eq]
      have h1 := layerTowerEquiv_algebraMap_base H hL (algebraMap k L c)
      simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      rw [h1]
      exact W.2.2 c⟩

def placeFromLayerTower (hL : layerTowerEq H) (W : towerPlace k (towerLayerField H) A l (layerPlaces₂ H)) : towerPlace k L A l S :=
  ⟨W.1.comap (layerTowerEquiv H hL).symm.toRingHom, fun h => W.2.1 (by
      ext b
      refine ⟨fun _ => ValuationSubring.mem_top _, fun _ => ?_⟩
      have hb : layerTowerEquiv H hL b ∈ W.1.comap (layerTowerEquiv H hL).symm.toRingHom := by
        rw [h]; exact ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap] at hb
      simpa using hb),
    fun c => by
      rw [ValuationSubring.mem_comap]
      have h1 := layerTowerEquiv_algebraMap_base H hL (algebraMap k L c)
      simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      rw [← h1, RingEquiv.symm_apply_apply, ← algebraMap_constant_layer_eq]
      exact W.2.2 c⟩

end LayerPlaceCorrespondence

end G
end PadicSections

end
