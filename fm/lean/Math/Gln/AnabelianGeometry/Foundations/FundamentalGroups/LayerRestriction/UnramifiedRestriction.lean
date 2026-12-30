import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerRestriction.Surjectivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.TowerMonotone

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

attribute [local instance] layerConstantAlgebra layerAmbientAlgebra
attribute [local instance high] layerTowerAlgebra

variable (H : Subgroup (towerGaloisGroup₂ k L A l S))

theorem unramifiedTower_le_layerTower :
    twT k (towerLayerField H) A l ∅ ≤ twT k (towerLayerField H) A l (layerPlaces₂ H) :=
  twT_mono₂ (k := k) (L := towerLayerField H) (A := A) l (Set.empty_subset _)

abbrev unramifiedSubtowerAlgebra : Algebra (twT k (towerLayerField H) A l ∅) (twT k (towerLayerField H) A l (layerPlaces₂ H)) :=
  (IntermediateField.inclusion (unramifiedTower_le_layerTower H)).toRingHom.toAlgebra

attribute [local instance high] unramifiedSubtowerAlgebra

theorem coe_unramifiedTower_to_layerTower (y : twT k (towerLayerField H) A l ∅) :
    ((algebraMap (twT k (towerLayerField H) A l ∅) (twT k (towerLayerField H) A l (layerPlaces₂ H)) y :
      twT k (towerLayerField H) A l (layerPlaces₂ H)) : A) = (y : A) := by
  rw [RingHom.algebraMap_toAlgebra]
  exact IntermediateField.coe_inclusion (unramifiedTower_le_layerTower H) y

abbrev layerSMulUnramifiedTower : SMul (towerLayerField H) (twT k (towerLayerField H) A l ∅) := (layerTowerAlgebra H ∅).toSMul
abbrev unramifiedSMulLayerTower : SMul (twT k (towerLayerField H) A l ∅) (twT k (towerLayerField H) A l (layerPlaces₂ H)) :=
  (unramifiedSubtowerAlgebra H).toSMul
abbrev layerSMulLayerTower : SMul (towerLayerField H) (twT k (towerLayerField H) A l (layerPlaces₂ H)) :=
  (layerTowerAlgebra H (layerPlaces₂ H)).toSMul

attribute [local instance high] layerSMulUnramifiedTower unramifiedSMulLayerTower layerSMulLayerTower

theorem isScalarTower_unramifiedTower_layerTower :
    IsScalarTower (towerLayerField H) (twT k (towerLayerField H) A l ∅) (twT k (towerLayerField H) A l (layerPlaces₂ H)) := by
  refine @IsScalarTower.of_algebraMap_eq (towerLayerField H) (twT k (towerLayerField H) A l ∅)
    (twT k (towerLayerField H) A l (layerPlaces₂ H)) _ _ _ (layerTowerAlgebra H ∅) (unramifiedSubtowerAlgebra H)
    (layerTowerAlgebra H (layerPlaces₂ H)) fun c => Subtype.ext ?_
  rw [coe_unramifiedTower_to_layerTower, coe_algebraMap_layer_tower, coe_algebraMap_layer_tower]

attribute [local instance] isScalarTower_unramifiedTower_layerTower

theorem normal_unramifiedTower₂ : Normal (towerLayerField H) (twT k (towerLayerField H) A l ∅) :=
  (isGalois_proLTower k (towerLayerField H) A l ∅).to_normal

theorem normal_layerTower : Normal (towerLayerField H) (twT k (towerLayerField H) A l (layerPlaces₂ H)) :=
  (isGalois_proLTower k (towerLayerField H) A l (layerPlaces₂ H)).to_normal

attribute [local instance] normal_unramifiedTower₂ normal_layerTower

def restrictToUnramifiedTower (hL : layerTowerEq H) : H →* towerGaloisGroup₂ k (towerLayerField H) A l ∅ :=
  (AlgEquiv.restrictNormalHom (twT k (towerLayerField H) A l ∅)).comp (layerTowerAction H hL)

theorem restrictToUnramifiedTower_apply (hL : layerTowerEq H) (g : H) :
    restrictToUnramifiedTower H hL g = (layerTowerAction H hL g).restrictNormal (twT k (towerLayerField H) A l ∅) := rfl

theorem restrictToUnramifiedTower_coe (hL : layerTowerEq H) (g : H) (y : A) (h₁ : y ∈ twT k (towerLayerField H) A l ∅)
    (h₂ : y ∈ twT k L A l S) :
    ((restrictToUnramifiedTower H hL g ⟨y, h₁⟩ : twT k (towerLayerField H) A l ∅) : A) =
      (((g : towerGaloisGroup₂ k L A l S) ⟨y, h₂⟩ : twT k L A l S) : A) := by
  rw [← coe_unramifiedTower_to_layerTower H (restrictToUnramifiedTower H hL g ⟨y, h₁⟩), restrictToUnramifiedTower_apply,
    AlgEquiv.restrictNormal_commutes, layerTowerAction_coe]
  congr 2

theorem restrictToUnramifiedTower_surj (hL : layerTowerEq H) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) :
    Function.Surjective (restrictToUnramifiedTower H hL) :=
  (AlgEquiv.restrictNormalHom_surjective (twT k (towerLayerField H) A l (layerPlaces₂ H))).comp
    (layerTowerAction_surjective H hL hH)

theorem restrictToUnramifiedTower_one (hL : layerTowerEq H) (g : H) :
    restrictToUnramifiedTower H hL g = 1 ↔ ∀ (y : twT k (towerLayerField H) A l ∅) (y' : twT k (towerLayerField H) A l (layerPlaces₂ H)),
      (y' : A) = (y : A) → ((layerTowerAction H hL g y' : twT k (towerLayerField H) A l (layerPlaces₂ H)) : A) = (y' : A) := by
  constructor
  · intro h y y' hy
    have h1 := congrArg (fun σ : towerGaloisGroup₂ k (towerLayerField H) A l ∅ => ((σ y : twT k (towerLayerField H) A l ∅) : A)) h
    simp only [AlgEquiv.one_apply] at h1
    have hy' : y' = algebraMap (twT k (towerLayerField H) A l ∅) (twT k (towerLayerField H) A l (layerPlaces₂ H)) y :=
      Subtype.ext (by rw [coe_unramifiedTower_to_layerTower, hy])
    rw [hy', ← AlgEquiv.restrictNormal_commutes, ← restrictToUnramifiedTower_apply, coe_unramifiedTower_to_layerTower, coe_unramifiedTower_to_layerTower]
    exact h1
  · intro h
    refine AlgEquiv.ext fun y => Subtype.ext ?_
    rw [AlgEquiv.one_apply, ← coe_unramifiedTower_to_layerTower H (restrictToUnramifiedTower H hL g y), restrictToUnramifiedTower_apply,
      AlgEquiv.restrictNormal_commutes]
    exact (h y _ (coe_unramifiedTower_to_layerTower H y)).trans (coe_unramifiedTower_to_layerTower H y)

end G
end PadicSections

end
