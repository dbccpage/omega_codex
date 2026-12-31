import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerRestriction.PlaceCorrespondence

noncomputable section

namespace PadicSections
namespace G

open B

section LayerPlaceStabilizers

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

attribute [local instance] layerConstantAlgebra layerAmbientAlgebra
attribute [local instance high] layerTowerAlgebra

variable (H : Subgroup (towerGaloisGroup₂ k L A l S))

theorem mem_twStab_iff {S' : Set (HPlace k L)} (W : towerPlace k L A l S') (σ : towerGaloisGroup₂ k L A l S') :
    σ ∈ twStab W ↔ ∀ a, σ a ∈ W.1 ↔ a ∈ W.1 := Iff.rfl

theorem placeToLayerTower_placeFromLayerTower (hL : layerTowerEq H) (W : towerPlace k (towerLayerField H) A l (layerPlaces₂ H)) :
    placeToLayerTower H hL (placeFromLayerTower H hL W) = W := by
  apply Subtype.ext
  ext a
  change (layerTowerEquiv H hL).symm.toRingHom ((layerTowerEquiv H hL).toRingHom a) ∈ W.1 ↔ a ∈ W.1
  simp

theorem layerTowerAction_mem_twStab_iff (hL : layerTowerEq H) (g : H) (W : towerPlace k L A l S) :
    layerTowerAction H hL g ∈ twStab (placeToLayerTower H hL W) ↔ (g : towerGaloisGroup₂ k L A l S) ∈ twStab W := by
  have hm : ∀ a, a ∈ (placeToLayerTower H hL W).1 ↔ layerTowerEquiv H hL a ∈ W.1 := fun a => Iff.rfl
  rw [mem_twStab_iff, mem_twStab_iff]
  simp only [hm, layerTowerEquiv_layerTowerAction]
  refine ⟨fun h b => ?_, fun h a => h _⟩
  have := h ((layerTowerEquiv H hL).symm b)
  rwa [RingEquiv.apply_symm_apply] at this

theorem subplacB_key (hL : layerTowerEq H) (W : towerPlace k L A l S) :
    (((placeToLayerTower H hL W).1.comap (algebraMap (towerLayerField H) (twT k (towerLayerField H) A l (layerPlaces₂ H)))).comap
      (algebraMap L (towerLayerField H))) = W.1.comap (algebraMap L (twT k L A l S)) := by
  ext x
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, ValuationSubring.mem_comap]
  change layerTowerEquiv H hL _ ∈ W.1 ↔ _
  rw [layerTowerEquiv_algebraMap_base]

theorem placeToLayerTower_over_layerPlaces (hL : layerTowerEq H) (W : towerPlace k L A l S)
    (hW : twOverSet k L S _ W.1) :
    ∃ V ∈ layerPlaces₂ H \ ∅,
      (placeToLayerTower H hL W).1.comap (algebraMap (towerLayerField H) (twT k (towerLayerField H) A l (layerPlaces₂ H))) = V.1 := by
  obtain ⟨V₀, hV₀, hE⟩ := hW
  have hne : (placeToLayerTower H hL W).1.comap
      (algebraMap (towerLayerField H) (twT k (towerLayerField H) A l (layerPlaces₂ H))) ≠ ⊤ := by
    intro h
    apply V₀.2.2
    rw [← hE, ← subplacB_key H hL W, h]
    ext x
    simp [ValuationSubring.mem_comap]
  refine ⟨⟨_, fun c => ?_, hne⟩, ⟨⟨V₀, hV₀, (subplacB_key H hL W).trans hE⟩, fun h => h⟩, rfl⟩
  rw [ValuationSubring.mem_comap]
  exact (placeToLayerTower H hL W).2.2 c

theorem twOverSet_placeFromLayerTower (hL : layerTowerEq H) (W : towerPlace k (towerLayerField H) A l (layerPlaces₂ H))
    (hW : ∃ V ∈ layerPlaces₂ H \ ∅,
      W.1.comap (algebraMap (towerLayerField H) (twT k (towerLayerField H) A l (layerPlaces₂ H))) = V.1) :
    twOverSet k L S _ (placeFromLayerTower H hL W).1 := by
  obtain ⟨V, ⟨⟨V₀, hV₀, hE0⟩, -⟩, hE⟩ := hW
  refine ⟨V₀, hV₀, ?_⟩
  rw [← hE0, ← hE]
  ext x
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, ValuationSubring.mem_comap]
  change (layerTowerEquiv H hL).symm _ ∈ W.1 ↔ _
  rw [← layerTowerEquiv_algebraMap_base H hL x, RingEquiv.symm_apply_apply]

end LayerPlaceStabilizers

end G
end PadicSections

end
