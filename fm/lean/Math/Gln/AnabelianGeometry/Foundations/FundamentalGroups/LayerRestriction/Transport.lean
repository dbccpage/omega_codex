import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerRestriction.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G

open B

section LayerTowerTransport

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

attribute [local instance] layerConstantAlgebra layerAmbientAlgebra

abbrev layerTowerAlgebra (H : Subgroup (towerGaloisGroup₂ k L A l S)) (S' : Set (HPlace k (towerLayerField H))) :
    Algebra (towerLayerField H) (twT k (towerLayerField H) A l S') := (twT k (towerLayerField H) A l S').algebra

attribute [local instance high] layerTowerAlgebra

theorem coe_algebraMap_layer_tower (H : Subgroup (towerGaloisGroup₂ k L A l S)) (S' : Set (HPlace k (towerLayerField H)))
    (c : towerLayerField H) :
    ((algebraMap (towerLayerField H) (twT k (towerLayerField H) A l S') c : twT k (towerLayerField H) A l S') : A) =
      ((c : twT k L A l S) : A) := by
  rw [IntermediateField.coe_algebraMap_apply, layerAmbientAlgebra, RingHom.algebraMap_toAlgebra,
    RingHom.comp_apply]
  simp

theorem coe_algebraMap_towerLayerField (H : Subgroup (towerGaloisGroup₂ k L A l S)) (x : L) :
    ((algebraMap L (towerLayerField H) x : towerLayerField H) : twT k L A l S) = algebraMap L (twT k L A l S) x := by
  rw [IntermediateField.coe_algebraMap_apply]

theorem tower_toRingEquiv_apply (g : towerGaloisGroup₂ k L A l S) (w : twT k L A l S) : g.toRingEquiv w = g w := rfl

def layerTowerEq (H : Subgroup (towerGaloisGroup₂ k L A l S)) : Prop :=
  ∀ y : A, y ∈ twT k (towerLayerField H) A l (layerPlaces₂ H) ↔ y ∈ twT k L A l S

variable (H : Subgroup (towerGaloisGroup₂ k L A l S))

def layerTowerEquiv (hL : layerTowerEq H) : twT k (towerLayerField H) A l (layerPlaces₂ H) ≃+* twT k L A l S where
  toFun y := ⟨y.1, (hL y.1).1 y.2⟩
  invFun y := ⟨y.1, (hL y.1).2 y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem layerTowerEquiv_apply (hL : layerTowerEq H) (z : twT k (towerLayerField H) A l (layerPlaces₂ H)) :
    layerTowerEquiv H hL z = ⟨(z : A), (hL _).1 z.2⟩ := rfl

theorem layerTowerEquiv_symm_apply (hL : layerTowerEq H) (z : twT k L A l S) :
    (layerTowerEquiv H hL).symm z = ⟨(z : A), (hL _).2 z.2⟩ := rfl

theorem layerTowerEquiv_coe (hL : layerTowerEq H) (z : twT k (towerLayerField H) A l (layerPlaces₂ H)) :
    ((layerTowerEquiv H hL z : twT k L A l S) : A) = (z : A) := by
  rw [layerTowerEquiv_apply]

theorem layerTowerEquiv_symm_coe (hL : layerTowerEq H) (z : twT k L A l S) :
    (((layerTowerEquiv H hL).symm z : twT k (towerLayerField H) A l (layerPlaces₂ H)) : A) = (z : A) := by
  rw [layerTowerEquiv_symm_apply]

theorem layerTowerEquiv_alg (hL : layerTowerEq H) (c : towerLayerField H) :
    layerTowerEquiv H hL (algebraMap (towerLayerField H) (twT k (towerLayerField H) A l (layerPlaces₂ H)) c) =
      (c : twT k L A l S) := by
  apply Subtype.ext
  rw [layerTowerEquiv_coe, coe_algebraMap_layer_tower]

theorem layerTowerEquiv_symm_c (hL : layerTowerEq H) (c : towerLayerField H) :
    (layerTowerEquiv H hL).symm (c : twT k L A l S) =
      algebraMap (towerLayerField H) (twT k (towerLayerField H) A l (layerPlaces₂ H)) c := by
  rw [RingEquiv.symm_apply_eq, layerTowerEquiv_alg]

theorem layerTowerAction_comm (hL : layerTowerEq H) (g : H) (c : towerLayerField H) :
    ((layerTowerEquiv H hL).trans (((g : towerGaloisGroup₂ k L A l S)).toRingEquiv.trans (layerTowerEquiv H hL).symm))
      (algebraMap (towerLayerField H) (twT k (towerLayerField H) A l (layerPlaces₂ H)) c) =
      algebraMap (towerLayerField H) (twT k (towerLayerField H) A l (layerPlaces₂ H)) c := by
  have hc : (g : towerGaloisGroup₂ k L A l S) (c : twT k L A l S) = c :=
    (IntermediateField.mem_fixedField_iff _ _).1 c.2 _ g.2
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply, layerTowerEquiv_alg, tower_toRingEquiv_apply, hc,
    layerTowerEquiv_symm_c]

def layerTowerAut (hL : layerTowerEq H) (g : H) :
    twT k (towerLayerField H) A l (layerPlaces₂ H) ≃ₐ[towerLayerField H] twT k (towerLayerField H) A l (layerPlaces₂ H) :=
  AlgEquiv.ofRingEquiv (f := (layerTowerEquiv H hL).trans
      (((g : towerGaloisGroup₂ k L A l S)).toRingEquiv.trans (layerTowerEquiv H hL).symm)) (layerTowerAction_comm H hL g)

theorem layerTowerAut_coe (hL : layerTowerEq H) (g : H) (y : twT k (towerLayerField H) A l (layerPlaces₂ H)) :
    ((layerTowerAut H hL g y : twT k (towerLayerField H) A l (layerPlaces₂ H)) : A) =
      (((g : towerGaloisGroup₂ k L A l S) (layerTowerEquiv H hL y) : twT k L A l S) : A) := by
  rw [layerTowerAut, AlgEquiv.ofRingEquiv_apply, RingEquiv.trans_apply, RingEquiv.trans_apply,
    layerTowerEquiv_symm_coe, tower_toRingEquiv_apply]

theorem layerTowerAut_one (hL : layerTowerEq H) : layerTowerAut H hL 1 = 1 := by
  refine AlgEquiv.ext fun y => Subtype.ext ?_
  rw [layerTowerAut_coe, OneMemClass.coe_one, AlgEquiv.one_apply, AlgEquiv.one_apply, layerTowerEquiv_coe]

theorem layerTowerAut_mul (hL : layerTowerEq H) (g h : H) :
    layerTowerAut H hL (g * h) = layerTowerAut H hL g * layerTowerAut H hL h := by
  refine AlgEquiv.ext fun y => Subtype.ext ?_
  rw [AlgEquiv.mul_apply, layerTowerAut_coe, layerTowerAut_coe, Subgroup.coe_mul,
    AlgEquiv.mul_apply]
  congr 2

def layerTowerAction (hL : layerTowerEq H) :
    H →* (twT k (towerLayerField H) A l (layerPlaces₂ H) ≃ₐ[towerLayerField H] twT k (towerLayerField H) A l (layerPlaces₂ H)) where
  toFun := layerTowerAut H hL
  map_one' := layerTowerAut_one H hL
  map_mul' := layerTowerAut_mul H hL

theorem layerTowerAction_coe (hL : layerTowerEq H) (g : H) (y : twT k (towerLayerField H) A l (layerPlaces₂ H)) :
    ((layerTowerAction H hL g y : twT k (towerLayerField H) A l (layerPlaces₂ H)) : A) =
      (((g : towerGaloisGroup₂ k L A l S) (layerTowerEquiv H hL y) : twT k L A l S) : A) :=
  layerTowerAut_coe H hL g y

end LayerTowerTransport

end G
end PadicSections

end
