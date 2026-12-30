import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CompleteCurves.PlaceFibres
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CompleteCurves.PlaceImages

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (BaseAtEveryPrime)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime (F g mk x)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (BaseAtEveryPrime)
export _root_.AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0 (ArithAtEveryPrime)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.ClassExtension₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitPlaceStabiliser
open AbsoluteGrothendieck.L0 (Qb)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

def fixedFieldPlacesOverAtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) (b : Place (Qb p) (T.M ⊤)) : Set (Place (Qb p) (T.M V)) :=
  {V' | V'.1.comap (algebraMap (T.M ⊤) (T.M V)) = b.1}

def placeUnderImageAtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) (O : Place (Qb p) T.KK) (g : T.D) :
    Place (Qb p) (T.M V) :=
  splitPlaceBelowAtEveryPrime T V (towerPlaceImageAtEveryPrime T g.2 O)

theorem placeUnderImage_mem_atEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) (O : Place (Qb p) T.KK) (g : T.D) :
    placeUnderImageAtEveryPrime T V O g ∈ fixedFieldPlacesOverAtEveryPrime T V (splitPlaceBelowAtEveryPrime T ⊤ O) := by
  show ((towerPlaceImageAtEveryPrime T g.2 O).1.comap (algebraMap (T.M V) T.KK)).comap (algebraMap (T.M ⊤) (T.M V)) =
    O.1.comap (algebraMap (T.M ⊤) T.KK)
  rw [comap_comap_towerFixedField_atEveryPrime]
  ext z
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap]
  show (z : T.KK) ∈ (towerPlaceImageAtEveryPrime T g.2 O).1 ↔ (z : T.KK) ∈ O.1
  rw [mem_towerPlaceImage_iff₂_atEveryPrime, splitTowerAction_eq_self_of_mem_fixedField_atEveryPrime (V := ⊤) ⟨T.D.inv_mem g.2, Subgroup.mem_top _⟩ (z : T.KK) z.2]

theorem placeUnderImage_surj_atEveryPrime (T : PreAtEveryPrime A) (V : Subgroup X.F) (O : Place (Qb p) T.KK)
    {V' : Place (Qb p) (T.M V)} (h : V' ∈ fixedFieldPlacesOverAtEveryPrime T.toPre0AtEveryPrime V (splitPlaceBelowAtEveryPrime T.toPre0AtEveryPrime ⊤ O)) :
    ∃ g, placeUnderImageAtEveryPrime T.toPre0AtEveryPrime V O g = V' := by
  obtain ⟨O', hO'⟩ := exists_splitTower_place_over_atEveryPrime T V V'
  have h' : V'.1.comap (algebraMap (T.M ⊤) (T.M V)) = O.1.comap (algebraMap (T.M ⊤) T.KK) := h
  rw [← hO', comap_comap_towerFixedField_atEveryPrime] at h'
  have h1 : ∀ z ∈ T.M ⊤, z ∈ O.1 ↔ z ∈ O'.1 := fun z hz => (SetLike.ext_iff.mp h' ⟨z, hz⟩).symm
  obtain ⟨d, -, hd⟩ := (place_trace_eq_iff_conjugate_atEveryPrime T.toPre0AtEveryPrime ⊤ isOpen_univ O O').mp h1
  refine ⟨⟨d, hd.1⟩, Subtype.ext ?_⟩
  rw [placeUnderImageAtEveryPrime, splitPlaceBelow_val_atEveryPrime, ← hO', moves_place_unique₂_atEveryPrime T.toPre0AtEveryPrime (moves_towerPlaceImage₂_atEveryPrime T.toPre0AtEveryPrime hd.1 O) hd]

theorem placeUnderImage_eq_atEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F))
    (O : Place (Qb p) T.KK) (g g' : T.D) :
    placeUnderImageAtEveryPrime T V O g = placeUnderImageAtEveryPrime T V O g' ↔ ∃ v ∈ V, T.SplitTowerMapsPlace ((g' : X.F)⁻¹ * v * g) O O := by
  have hg := moves_towerPlaceImage₂_atEveryPrime T g.2 O
  have hg' := moves_towerPlaceImage₂_atEveryPrime T g'.2 O
  constructor
  · intro h
    have h1 : ∀ z ∈ T.M V, z ∈ (towerPlaceImageAtEveryPrime T g.2 O).1 ↔ z ∈ (towerPlaceImageAtEveryPrime T g'.2 O).1 := fun z hz => by
      have e := congrArg (fun P : Place (Qb p) (T.M V) => (⟨z, hz⟩ : T.M V) ∈ P.1) h
      exact propext_iff.mp e
    obtain ⟨v, hv, hm⟩ := (place_trace_eq_iff_conjugate_atEveryPrime T V hV _ _).mp h1
    refine ⟨v, hv, ?_⟩
    have := moves_place_mul₂_atEveryPrime T (moves_place_mul₂_atEveryPrime T hg hm) (moves_place_inv₂_atEveryPrime T hg')
    rwa [← mul_assoc] at this
  · rintro ⟨v, hv, hm⟩
    have h2 := moves_place_mul₂_atEveryPrime T (moves_place_mul₂_atEveryPrime T (moves_place_inv₂_atEveryPrime T hg) hm) hg'
    have e : (g' : X.F) * ((g' : X.F)⁻¹ * v * g * (g : X.F)⁻¹) = v := by group
    rw [e] at h2
    have h3 := (place_trace_eq_iff_conjugate_atEveryPrime T V hV _ _).mpr ⟨v, hv, h2⟩
    refine Subtype.ext (SetLike.ext fun w => ?_)
    exact h3 w w.2

theorem eq_one_of_moves_place_self₂_atEveryPrime (T : PreAtEveryPrime A) (O : Place (Qb p) T.KK) (g : X.F) (h : T.SplitTowerMapsPlace g O O) : g = 1 := by
  have h1 := T.cusp O ⟨SemidirectProduct.inl g, h.1⟩ rfl fun z => by rw [← splitTowerAction_eq_act_inl_atEveryPrime h.1]; exact h.2 z
  exact SemidirectProduct.inl_injective (φ := A.ρ1) ((congrArg Subtype.val h1).trans (map_one _).symm)

theorem ncard_placesOver_eq_relIndex_atEveryPrime (T : PreAtEveryPrime A) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) (O : Place (Qb p) T.KK) :
    (fixedFieldPlacesOverAtEveryPrime T.toPre0AtEveryPrime V (splitPlaceBelowAtEveryPrime T.toPre0AtEveryPrime ⊤ O)).ncard = (T.D ⊓ V).relIndex T.D := by
  have key : ∀ a b : T.D, placeUnderImageAtEveryPrime T.toPre0AtEveryPrime V O a = placeUnderImageAtEveryPrime T.toPre0AtEveryPrime V O b ↔
      b * a⁻¹ ∈ (T.D ⊓ V).subgroupOf T.D := by
    intro a b
    rw [placeUnderImage_eq_atEveryPrime T.toPre0AtEveryPrime V hV, Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨v, hv, hm⟩
      have h1 := eq_one_of_moves_place_self₂_atEveryPrime T O _ hm
      have e : v = (b : X.F) * (a : X.F)⁻¹ := calc
        v = b * ((b : X.F)⁻¹ * v * a) * (a : X.F)⁻¹ := by group
        _ = (b : X.F) * (a : X.F)⁻¹ := by rw [h1, mul_one]
      exact ⟨(b * a⁻¹).2, show (b : X.F) * (a : X.F)⁻¹ ∈ V from e ▸ hv⟩
    · intro h
      refine ⟨(b : X.F) * (a : X.F)⁻¹, h.2, ?_⟩
      rw [show (b : X.F)⁻¹ * ((b : X.F) * (a : X.F)⁻¹) * a = 1 by group]
      exact ⟨T.D.one_mem, fun z => by rw [splitTowerAction_one_atEveryPrime]⟩
  let S := fixedFieldPlacesOverAtEveryPrime T.toPre0AtEveryPrime V (splitPlaceBelowAtEveryPrime T.toPre0AtEveryPrime ⊤ O)
  let f : Quotient (QuotientGroup.rightRel ((T.D ⊓ V).subgroupOf T.D)) → S :=
    Quotient.lift (fun g => ⟨placeUnderImageAtEveryPrime T.toPre0AtEveryPrime V O g, placeUnderImage_mem_atEveryPrime T.toPre0AtEveryPrime V O g⟩)
      (fun a b hab => Subtype.ext ((key a b).mpr (QuotientGroup.rightRel_apply.mp hab)))
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      induction x using Quotient.inductionOn
      induction y using Quotient.inductionOn
      exact Quotient.sound (QuotientGroup.rightRel_apply.mpr ((key _ _).mp (congrArg Subtype.val hxy)))
    · rintro ⟨V', hV'⟩
      obtain ⟨g, hg⟩ := placeUnderImage_surj_atEveryPrime T V O hV'
      exact ⟨Quotient.mk _ g, Subtype.ext hg⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hf),
    Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel _)]
  rfl

end

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.ClassExtension₂
