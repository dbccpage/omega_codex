import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerStatement
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.CriterionHypotheses
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.LevelField
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.ChainOfRoots

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.B

namespace LevelKummerProof

open TowerFixedFieldGalois LevelFunctionFieldProof RootsDivisorTransport

theorem levelKummerClause_of (hG : PadicSections.G.GaloisTowerGroupIsProL) (hK2 : PadicSections.G.TowerKummerTheory) : LevelKummerClause := by
  intro p l _ _ K _ _ k _ _ _ F _ _ A _ _ G _ d ρ hH J
  obtain ⟨hlp, hK, hb, ha, hbk, ⟨J₀, hc⟩, hlift⟩ := hH
  have hTw := hG k F A l ∅ hb
  have hgal : IsGalois F (TT k A F l) := hTw.1
  have hb' : ∀ g : G, d g = 1 → ∀ x : F,
      ρ g (algebraMap F (TT k A F l) x) = algebraMap F (TT k A F l) x := hbk
  letI : Algebra k (TT k A F l) := towerConstAlgebra l
  haveI : IsScalarTower k F (TT k A F l) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro f D hf hdiv
  let E := IntermediateField.fixedField (GaloisImage₂ d ρ hb' (Sab d ρ (J : Set (TT k A F l))))
  have hle := fix_le d ρ hb' J₀ hc (J : Set (TT k A F l))
  have hfdJ : FiniteDimensional F (IntermediateField.adjoin F
      ((J₀ : Set (TT k A F l)) ∪ (J : Set (TT k A F l)))) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have hfd : FiniteDimensional F E :=
    Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion hle).injective
  have hfx := fx_eq (p := p) d ρ hb' (J : Set (TT k A F l))
  let Hs : Subgroup (PadicSections.G.towerGaloisGroup₂ k F A l ∅) := E.fixingSubgroup
  have hHo : IsOpen (Hs : Set (PadicSections.G.towerGaloisGroup₂ k F A l ∅)) := IntermediateField.fixingSubgroup_isOpen E
  have hLH : IntermediateField.fixedField Hs = E := InfiniteGalois.fixedField_fixingSubgroup E
  obtain ⟨z, hz⟩ := roots_exist hb.1 hb.2.2.2.2.1 hb.2.2.2.2.2
  have hcl := (hK2 k F A l ∅ hb z hz Hs hHo 1).1
  letI : Algebra k (PadicSections.G.towerLayerField Hs) := PadicSections.G.layerConstantAlgebra Hs
  have hmem : ∀ x : TT k A F l,
      x ∈ fx k ρ (Sab d ρ (J : Set (TT k A F l))) ↔ x ∈ IntermediateField.fixedField Hs := by
    intro x
    rw [hfx, hLH]
    rfl
  let eF : fx k ρ (Sab d ρ (J : Set (TT k A F l))) ≃+* PadicSections.G.towerLayerField Hs :=
    { toFun := fun x => ⟨x.1, (hmem x.1).1 x.2⟩
      invFun := fun x => ⟨x.1, (hmem x.1).2 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have hcomp : ∀ c : k, eF (algebraMap k _ c) = algebraMap k (PadicSections.G.towerLayerField Hs) (RingEquiv.refl k c) :=
    fun c => Subtype.ext rfl
  have hD := isDivOf_tr eF hcomp f (l • D) hdiv
  have hf' : eF f ≠ 0 := fun h0 => hf (eF.injective (h0.trans (map_zero eF).symm))
  let u : (PadicSections.G.towerLayerField Hs)ˣ := Units.mk0 (eF f) hf'
  have hu : u ∈ PadicSections.G.twUSet k (PadicSections.G.towerLayerField Hs) (PadicSections.G.layerPlaces₂ Hs) (l ^ 1) := by
    refine ⟨_, hD, fun V _ => ?_⟩
    refine mapDomain_dvd eF hcomp (l • D) _ (fun V => ?_) V
    rw [Finsupp.smul_apply, nsmul_eq_mul, pow_one]
    exact dvd_mul_right _ _
  obtain ⟨y, hy⟩ := hcl u hu
  exact ⟨y, by rw [pow_one] at hy; exact hy⟩

end LevelKummerProof

end PadicSections.G.Mv
