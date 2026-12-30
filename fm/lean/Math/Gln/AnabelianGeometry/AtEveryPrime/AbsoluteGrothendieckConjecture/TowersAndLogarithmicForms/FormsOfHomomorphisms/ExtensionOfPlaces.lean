import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.FormsOfHomomorphisms.ExtensionOfPlaces
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.TowerDefs

namespace AbsoluteGrothendieck.CrossedProductTowers.DE
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem exists_place_comap_fixedField_eq_atEveryPrime (T : PreAtEveryPrime A) (V : Subgroup X.F) (b : Place (Qb p) (T.M V)) :
    ∃ O : Place (Qb p) T.KK, O.1.comap (algebraMap (T.M V) T.KK) = b.1 := by
  obtain ⟨O, hO⟩ := exists_valuationSubring_comap_eq₁₆ (algebraMap (T.M V) T.KK) b.1
  refine ⟨⟨O, fun c => ?_, fun h => ?_⟩, hO⟩
  · have h1 : algebraMap (Qb p) (T.M V) c ∈ b.1 := b.2.1 c
    rw [← hO, ValuationSubring.mem_comap] at h1
    exact h1
  · apply b.2.2
    rw [← hO, h]
    ext z
    simp

theorem towerAction_eq_act_inl_of_mem₂_atEveryPrime {T : Pre0AtEveryPrime A} {d : X.F} (hd : d ∈ T.D) (z : T.KK) :
    T.a d z = T.act ⟨SemidirectProduct.inl d, hd⟩ z := dif_pos hd

theorem towerAction_mul_apply₂_atEveryPrime {T : Pre0AtEveryPrime A} {d d' : X.F} (hd : d ∈ T.D) (hd' : d' ∈ T.D) (z : T.KK) :
    T.a (d * d') z = T.a d (T.a d' z) := by
  have h : d * d' ∈ T.D := T.D.mul_mem hd hd'
  rw [towerAction_eq_act_inl_of_mem₂_atEveryPrime h, towerAction_eq_act_inl_of_mem₂_atEveryPrime hd, towerAction_eq_act_inl_of_mem₂_atEveryPrime hd']
  have : (⟨SemidirectProduct.inl (d * d'), h⟩ : T.E) = ⟨SemidirectProduct.inl d, hd⟩ * ⟨SemidirectProduct.inl d', hd'⟩ :=
    Subtype.ext (map_mul SemidirectProduct.inl d d')
  rw [this, map_mul]
  rfl

theorem towerAction_one_apply_atEveryPrime (T : Pre0AtEveryPrime A) (z : T.KK) : T.a 1 z = z := by
  have h : (1 : X.F) ∈ T.D := T.D.one_mem
  rw [towerAction_eq_act_inl_of_mem₂_atEveryPrime h]
  have : (⟨SemidirectProduct.inl 1, h⟩ : T.E) = 1 := Subtype.ext (map_one SemidirectProduct.inl)
  rw [this, map_one]
  rfl

theorem towerAction_inv_apply_apply_atEveryPrime {T : Pre0AtEveryPrime A} {d : X.F} (hd : d ∈ T.D) (z : T.KK) : T.a d⁻¹ (T.a d z) = z := by
  rw [← towerAction_mul_apply₂_atEveryPrime (T.D.inv_mem hd) hd, inv_mul_cancel, towerAction_one_apply_atEveryPrime]

theorem towerAction_apply_inv_apply_atEveryPrime {T : Pre0AtEveryPrime A} {d : X.F} (hd : d ∈ T.D) (z : T.KK) : T.a d (T.a d⁻¹ z) = z := by
  rw [← towerAction_mul_apply₂_atEveryPrime hd (T.D.inv_mem hd), mul_inv_cancel, towerAction_one_apply_atEveryPrime]

theorem eq_of_towerAction_apply_eq_atEveryPrime {T : Pre0AtEveryPrime A} {d d' : X.F} (hd : d ∈ T.D) (hd' : d' ∈ T.D) (h : ∀ z, T.a d z = T.a d' z) :
    d = d' := by
  have h1 : T.act ⟨SemidirectProduct.inl d, hd⟩ = T.act ⟨SemidirectProduct.inl d', hd'⟩ := by
    ext z; rw [← towerAction_eq_act_inl_of_mem₂_atEveryPrime hd, ← towerAction_eq_act_inl_of_mem₂_atEveryPrime hd']; exact h z
  have h2 := congrArg Subtype.val (T.faith h1)
  exact SemidirectProduct.inl_injective h2

theorem towerAction_apply_eq_self_of_mem_fixedField_atEveryPrime {T : Pre0AtEveryPrime A} {V : Subgroup X.F} {d : X.F} (hd : d ∈ T.D ⊓ V) (z : T.KK) (hz : z ∈ T.M V) :
    T.a d z = z := hz d hd

end

end AbsoluteGrothendieck.CrossedProductTowers.DE
