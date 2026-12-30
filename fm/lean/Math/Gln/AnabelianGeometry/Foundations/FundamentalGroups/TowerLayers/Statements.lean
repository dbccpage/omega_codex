import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerLayer

noncomputable section

namespace PadicSections
namespace G

open B

def ProLTowerGoingUp : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
      letI := layerConstantAlgebra H
      letI := layerAmbientAlgebra H
      ∀ E : IntermediateField L A, FiniteDimensional L E → IsGalois L E →
        (∃ a : ℕ, Module.finrank L E = l ^ a) → twUnramOff k L A S E →
        ∀ y ∈ E, y ∈ twT k (towerLayerField H) A l (layerPlaces₂ H)

def isUnramifiedGaloisLExtension₂ (k K A : Type) [Field k] [Field K] [Algebra k K] [Field A] [Algebra K A] (l : ℕ)
    (S : Set (HPlace k K)) (E : IntermediateField K A) : Prop :=
  FiniteDimensional K E ∧ IsGalois K E ∧ (∃ a : ℕ, Module.finrank K E = l ^ a) ∧
    twUnramOff k K A S E

theorem proLTower_le_of_forall_unramified {k K A : Type} [Field k] [Field K] [Algebra k K] [Field A] [Algebra K A]
    (l : ℕ) (S : Set (HPlace k K)) (T : IntermediateField K A)
    (h : ∀ E : IntermediateField K A, isUnramifiedGaloisLExtension₂ k K A l S E → ∀ y ∈ E, y ∈ T) :
    ∀ y ∈ twT k K A l S, y ∈ T := by
  have : twT k K A l S ≤ T := iSup_le fun E => fun y hy => h E.1 E.2 y hy
  exact fun y hy => this hy

def ProLTowerGoingDown : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
      letI := layerConstantAlgebra H
      letI := layerAmbientAlgebra H
      ∀ E : IntermediateField (towerLayerField H) A, isUnramifiedGaloisLExtension₂ k (towerLayerField H) A l (layerPlaces₂ H) E →
        ∀ y ∈ E, y ∈ twT k L A l S

set_option synthInstance.maxHeartbeats 200000 in
theorem proLTower_layer_of_up_of_down (hU : ProLTowerGoingUp) (hD : ProLTowerGoingDown) : LayerTowerEqTower := by
  intro k L A _ _ _ _ _ l S hb H hH
  let _ := layerConstantAlgebra H
  let _ := layerAmbientAlgebra H
  intro y
  constructor
  · intro hy
    let TH : IntermediateField (towerLayerField H) A :=
      (twT k L A l S).toSubfield.toIntermediateField (fun x => ((x : twT k L A l S)).2)
    exact proLTower_le_of_forall_unramified l (layerPlaces₂ H) TH (fun E hE z hz => hD k L A l S hb H hH E hE z hz) y hy
  · intro hy
    let TL : IntermediateField L A :=
      (twT k (towerLayerField H) A l (layerPlaces₂ H)).toSubfield.toIntermediateField
        (fun x => (twT k (towerLayerField H) A l (layerPlaces₂ H)).algebraMap_mem (algebraMap L (towerLayerField H) x))
    exact proLTower_le_of_forall_unramified l S TL (fun E hE z hz => hU k L A l S hb H hH E hE.1 hE.2.1 hE.2.2.1 hE.2.2.2 z hz) y hy

end G
end PadicSections

end
