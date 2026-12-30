import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.RatioField.PlaceFibres
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CompleteCurves.PlaceImages

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith.mk
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith.mk
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Base (F g mk x)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base.mk
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base.mk
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
export _root_.AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0 (Arith)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.ClassExtension₂
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.ClassExtension₂
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitPlaceStabiliser
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitPlaceStabiliser
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre.mk
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre.mk
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre0
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre0.mk
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre0.mk


namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.ClassExtension₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitPlaceStabiliser
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}

def fixedFieldPlacesOver (T : Pre0 A) (V : Subgroup X.F) (b : Place (Qb p) (T.M ⊤)) : Set (Place (Qb p) (T.M V)) :=
  {V' | V'.1.comap (algebraMap (T.M ⊤) (T.M V)) = b.1}

def placeUnderImage (T : Pre0 A) (V : Subgroup X.F) (O : Place (Qb p) T.KK) (g : T.D) :
    Place (Qb p) (T.M V) :=
  splitPlaceBelow T V (towerPlaceImage T g.2 O)

theorem placeUnderImage_mem (T : Pre0 A) (V : Subgroup X.F) (O : Place (Qb p) T.KK) (g : T.D) :
    placeUnderImage T V O g ∈ fixedFieldPlacesOver T V (splitPlaceBelow T ⊤ O) := by
  show ((towerPlaceImage T g.2 O).1.comap (algebraMap (T.M V) T.KK)).comap (algebraMap (T.M ⊤) (T.M V)) =
    O.1.comap (algebraMap (T.M ⊤) T.KK)
  rw [comap_comap_towerFixedField]
  ext z
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap]
  show (z : T.KK) ∈ (towerPlaceImage T g.2 O).1 ↔ (z : T.KK) ∈ O.1
  rw [mem_towerPlaceImage_iff₂, splitTowerAction_eq_self_of_mem_fixedField (V := ⊤) ⟨T.D.inv_mem g.2, Subgroup.mem_top _⟩ (z : T.KK) z.2]

theorem placeUnderImage_surj (T : Pre A) (V : Subgroup X.F) (O : Place (Qb p) T.KK)
    {V' : Place (Qb p) (T.M V)} (h : V' ∈ fixedFieldPlacesOver T.toPre0 V (splitPlaceBelow T.toPre0 ⊤ O)) :
    ∃ g, placeUnderImage T.toPre0 V O g = V' := by
  obtain ⟨O', hO'⟩ := exists_splitTower_place_over T V V'
  have h' : V'.1.comap (algebraMap (T.M ⊤) (T.M V)) = O.1.comap (algebraMap (T.M ⊤) T.KK) := h
  rw [← hO', comap_comap_towerFixedField] at h'
  have h1 : ∀ z ∈ T.M ⊤, z ∈ O.1 ↔ z ∈ O'.1 := fun z hz => (SetLike.ext_iff.mp h' ⟨z, hz⟩).symm
  obtain ⟨d, -, hd⟩ := (place_trace_eq_iff_conjugate T.toPre0 ⊤ isOpen_univ O O').mp h1
  refine ⟨⟨d, hd.1⟩, Subtype.ext ?_⟩
  rw [placeUnderImage, splitPlaceBelow_val, ← hO', moves_place_unique₂ T.toPre0 (moves_towerPlaceImage₂ T.toPre0 hd.1 O) hd]

theorem placeUnderImage_eq (T : Pre0 A) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F))
    (O : Place (Qb p) T.KK) (g g' : T.D) :
    placeUnderImage T V O g = placeUnderImage T V O g' ↔ ∃ v ∈ V, T.SplitTowerMapsPlace ((g' : X.F)⁻¹ * v * g) O O := by
  have hg := moves_towerPlaceImage₂ T g.2 O
  have hg' := moves_towerPlaceImage₂ T g'.2 O
  constructor
  · intro h
    have h1 : ∀ z ∈ T.M V, z ∈ (towerPlaceImage T g.2 O).1 ↔ z ∈ (towerPlaceImage T g'.2 O).1 := fun z hz => by
      have e := congrArg (fun P : Place (Qb p) (T.M V) => (⟨z, hz⟩ : T.M V) ∈ P.1) h
      exact propext_iff.mp e
    obtain ⟨v, hv, hm⟩ := (place_trace_eq_iff_conjugate T V hV _ _).mp h1
    refine ⟨v, hv, ?_⟩
    have := moves_place_mul₂ T (moves_place_mul₂ T hg hm) (moves_place_inv₂ T hg')
    rwa [← mul_assoc] at this
  · rintro ⟨v, hv, hm⟩
    have h2 := moves_place_mul₂ T (moves_place_mul₂ T (moves_place_inv₂ T hg) hm) hg'
    have e : (g' : X.F) * ((g' : X.F)⁻¹ * v * g * (g : X.F)⁻¹) = v := by group
    rw [e] at h2
    have h3 := (place_trace_eq_iff_conjugate T V hV _ _).mpr ⟨v, hv, h2⟩
    refine Subtype.ext (SetLike.ext fun w => ?_)
    exact h3 w w.2

theorem eq_one_of_moves_place_self₂ (T : Pre A) (O : Place (Qb p) T.KK) (g : X.F) (h : T.SplitTowerMapsPlace g O O) : g = 1 := by
  have h1 := T.cusp O ⟨SemidirectProduct.inl g, h.1⟩ rfl fun z => by rw [← splitTowerAction_eq_act_inl h.1]; exact h.2 z
  exact SemidirectProduct.inl_injective (φ := A.ρ1) ((congrArg Subtype.val h1).trans (map_one _).symm)

theorem ncard_placesOver_eq_relIndex (T : Pre A) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) (O : Place (Qb p) T.KK) :
    (fixedFieldPlacesOver T.toPre0 V (splitPlaceBelow T.toPre0 ⊤ O)).ncard = (T.D ⊓ V).relIndex T.D := by
  have key : ∀ a b : T.D, placeUnderImage T.toPre0 V O a = placeUnderImage T.toPre0 V O b ↔
      b * a⁻¹ ∈ (T.D ⊓ V).subgroupOf T.D := by
    intro a b
    rw [placeUnderImage_eq T.toPre0 V hV, Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨v, hv, hm⟩
      have h1 := eq_one_of_moves_place_self₂ T O _ hm
      have e : v = (b : X.F) * (a : X.F)⁻¹ := calc
        v = b * ((b : X.F)⁻¹ * v * a) * (a : X.F)⁻¹ := by group
        _ = (b : X.F) * (a : X.F)⁻¹ := by rw [h1, mul_one]
      exact ⟨(b * a⁻¹).2, show (b : X.F) * (a : X.F)⁻¹ ∈ V from e ▸ hv⟩
    · intro h
      refine ⟨(b : X.F) * (a : X.F)⁻¹, h.2, ?_⟩
      rw [show (b : X.F)⁻¹ * ((b : X.F) * (a : X.F)⁻¹) * a = 1 by group]
      exact ⟨T.D.one_mem, fun z => by rw [splitTowerAction_one]⟩
  let S := fixedFieldPlacesOver T.toPre0 V (splitPlaceBelow T.toPre0 ⊤ O)
  let f : Quotient (QuotientGroup.rightRel ((T.D ⊓ V).subgroupOf T.D)) → S :=
    Quotient.lift (fun g => ⟨placeUnderImage T.toPre0 V O g, placeUnderImage_mem T.toPre0 V O g⟩)
      (fun a b hab => Subtype.ext ((key a b).mpr (QuotientGroup.rightRel_apply.mp hab)))
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      induction x using Quotient.inductionOn
      induction y using Quotient.inductionOn
      exact Quotient.sound (QuotientGroup.rightRel_apply.mpr ((key _ _).mp (congrArg Subtype.val hxy)))
    · rintro ⟨V', hV'⟩
      obtain ⟨g, hg⟩ := placeUnderImage_surj T V O hV'
      exact ⟨Quotient.mk _ g, Subtype.ext hg⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hf),
    Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel _)]
  rfl

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.ClassExtension₂
