import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.RiemannHurwitz.PlaceFibres
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.Places
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.RiemannHurwitz.PlaceImages

namespace AbsoluteGrothendieck.W83.TowerRiemannHurwitz₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.GA AbsoluteGrothendieck.CrossedProductTowers.DE

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

def towerPlacesOverAtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) (b : Place (Qb p) (T.M ⊤)) : Set (Place (Qb p) (T.M V)) :=
  {V' | V'.1.comap (algebraMap (T.M ⊤) (T.M V)) = b.1}

def towerPlaceUnderImageAtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) (hD : ∀ d, d ∈ T.D) (O : Place (Qb p) T.KK) (g : X.F) :
    Place (Qb p) (T.M V) :=
  fixedFieldPlaceAtEveryPrime T V (towerPlaceImageByElementAtEveryPrime T (hD g) O)

theorem towerPlaceUnderImage_mem_atEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) (hD : ∀ d, d ∈ T.D) (O : Place (Qb p) T.KK) (g : X.F) :
    towerPlaceUnderImageAtEveryPrime T V hD O g ∈ towerPlacesOverAtEveryPrime T V (fixedFieldPlaceAtEveryPrime T ⊤ O) := by
  show ((towerPlaceImageByElementAtEveryPrime T (hD g) O).1.comap (algebraMap (T.M V) T.KK)).comap (algebraMap (T.M ⊤) (T.M V)) =
    O.1.comap (algebraMap (T.M ⊤) T.KK)
  rw [comap_comap_fixedField_top_atEveryPrime]
  ext z
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap]
  show (z : T.KK) ∈ (towerPlaceImageByElementAtEveryPrime T (hD g) O).1 ↔ (z : T.KK) ∈ O.1
  rw [mem_towerPlaceImage_iff_atEveryPrime, towerAction_apply_eq_self_of_mem_fixedField_atEveryPrime (V := ⊤) ⟨hD g⁻¹, Subgroup.mem_top _⟩ (z : T.KK) z.2]

theorem towerPlaceUnderImage_surj_atEveryPrime (T : PreAtEveryPrime A) (V : Subgroup X.F) (hD : ∀ d, d ∈ T.D) (O : Place (Qb p) T.KK)
    {V' : Place (Qb p) (T.M V)} (h : V' ∈ towerPlacesOverAtEveryPrime T.toPre0AtEveryPrime V (fixedFieldPlaceAtEveryPrime T.toPre0AtEveryPrime ⊤ O)) :
    ∃ g, towerPlaceUnderImageAtEveryPrime T.toPre0AtEveryPrime V hD O g = V' := by
  obtain ⟨O', hO'⟩ := exists_place_comap_fixedField_eq_atEveryPrime T V V'
  have h' : V'.1.comap (algebraMap (T.M ⊤) (T.M V)) = O.1.comap (algebraMap (T.M ⊤) T.KK) := h
  rw [← hO', comap_comap_fixedField_top_atEveryPrime] at h'
  have h1 : ∀ z ∈ T.M ⊤, z ∈ O.1 ↔ z ∈ O'.1 := fun z hz => (SetLike.ext_iff.mp h' ⟨z, hz⟩).symm
  obtain ⟨d, -, hd⟩ := (places_agree_on_fixedField_iff_exists_mv_atEveryPrime T.toPre0AtEveryPrime ⊤ isOpen_univ O O').mp h1
  refine ⟨d, Subtype.ext ?_⟩
  rw [towerPlaceUnderImageAtEveryPrime, fixedFieldPlace_val_atEveryPrime, ← hO', place_move_unique_atEveryPrime T.toPre0AtEveryPrime (mv_img_atEveryPrime T.toPre0AtEveryPrime (hD d) O) hd]

theorem towerPlaceUnderImage_eq_atEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) (hD : ∀ d, d ∈ T.D)
    (O : Place (Qb p) T.KK) (g g' : X.F) :
    towerPlaceUnderImageAtEveryPrime T V hD O g = towerPlaceUnderImageAtEveryPrime T V hD O g' ↔ ∃ v ∈ V, T.MapsPlaceTo₃ (g'⁻¹ * v * g) O O := by
  have hg := mv_img_atEveryPrime T (hD g) O
  have hg' := mv_img_atEveryPrime T (hD g') O
  constructor
  · intro h
    have h1 : ∀ z ∈ T.M V, z ∈ (towerPlaceImageByElementAtEveryPrime T (hD g) O).1 ↔ z ∈ (towerPlaceImageByElementAtEveryPrime T (hD g') O).1 := fun z hz => by
      have e := congrArg (fun P : Place (Qb p) (T.M V) => (⟨z, hz⟩ : T.M V) ∈ P.1) h
      exact propext_iff.mp e
    obtain ⟨v, hv, hm⟩ := (places_agree_on_fixedField_iff_exists_mv_atEveryPrime T V hV _ _).mp h1
    refine ⟨v, hv, ?_⟩
    have := place_move_mul_atEveryPrime T (place_move_mul_atEveryPrime T hg hm) (place_move_inv_atEveryPrime T hg')
    rwa [← mul_assoc] at this
  · rintro ⟨v, hv, hm⟩
    have h2 := place_move_mul_atEveryPrime T (place_move_mul_atEveryPrime T (place_move_inv_atEveryPrime T hg) hm) hg'
    have e : g' * (g'⁻¹ * v * g * g⁻¹) = v := by group
    rw [e] at h2
    have h3 := (places_agree_on_fixedField_iff_exists_mv_atEveryPrime T V hV _ _).mpr ⟨v, hv, h2⟩
    refine Subtype.ext (SetLike.ext fun w => ?_)
    exact h3 w w.2

end

end AbsoluteGrothendieck.W83.TowerRiemannHurwitz₂
