import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.RiemannHurwitz.PlaceImages

namespace AbsoluteGrothendieck.W83.TowerRiemannHurwitz₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.GA AbsoluteGrothendieck.CrossedProductTowers.DE
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

def towerPlacesOver (T : Pre0 A) (V : Subgroup X.F) (b : Place (Qb p) (T.M ⊤)) : Set (Place (Qb p) (T.M V)) :=
  {V' | V'.1.comap (algebraMap (T.M ⊤) (T.M V)) = b.1}

def towerPlaceUnderImage (T : Pre0 A) (V : Subgroup X.F) (hD : ∀ d, d ∈ T.D) (O : Place (Qb p) T.KK) (g : X.F) :
    Place (Qb p) (T.M V) :=
  fixedFieldPlace T V (towerPlaceImageByElement T (hD g) O)

theorem towerPlaceUnderImage_mem (T : Pre0 A) (V : Subgroup X.F) (hD : ∀ d, d ∈ T.D) (O : Place (Qb p) T.KK) (g : X.F) :
    towerPlaceUnderImage T V hD O g ∈ towerPlacesOver T V (fixedFieldPlace T ⊤ O) := by
  show ((towerPlaceImageByElement T (hD g) O).1.comap (algebraMap (T.M V) T.KK)).comap (algebraMap (T.M ⊤) (T.M V)) =
    O.1.comap (algebraMap (T.M ⊤) T.KK)
  rw [comap_comap_fixedField_top]
  ext z
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap]
  show (z : T.KK) ∈ (towerPlaceImageByElement T (hD g) O).1 ↔ (z : T.KK) ∈ O.1
  rw [mem_towerPlaceImage_iff, towerAction_apply_eq_self_of_mem_fixedField (V := ⊤) ⟨hD g⁻¹, Subgroup.mem_top _⟩ (z : T.KK) z.2]

theorem towerPlaceUnderImage_surj (T : Pre A) (V : Subgroup X.F) (hD : ∀ d, d ∈ T.D) (O : Place (Qb p) T.KK)
    {V' : Place (Qb p) (T.M V)} (h : V' ∈ towerPlacesOver T.toPre0 V (fixedFieldPlace T.toPre0 ⊤ O)) :
    ∃ g, towerPlaceUnderImage T.toPre0 V hD O g = V' := by
  obtain ⟨O', hO'⟩ := exists_place_comap_fixedField_eq T V V'
  have h' : V'.1.comap (algebraMap (T.M ⊤) (T.M V)) = O.1.comap (algebraMap (T.M ⊤) T.KK) := h
  rw [← hO', comap_comap_fixedField_top] at h'
  have h1 : ∀ z ∈ T.M ⊤, z ∈ O.1 ↔ z ∈ O'.1 := fun z hz => (SetLike.ext_iff.mp h' ⟨z, hz⟩).symm
  obtain ⟨d, -, hd⟩ := (places_agree_on_fixedField_iff_exists_mv T.toPre0 ⊤ isOpen_univ O O').mp h1
  refine ⟨d, Subtype.ext ?_⟩
  rw [towerPlaceUnderImage, fixedFieldPlace_val, ← hO', place_move_unique T.toPre0 (mv_img T.toPre0 (hD d) O) hd]

theorem towerPlaceUnderImage_eq (T : Pre0 A) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) (hD : ∀ d, d ∈ T.D)
    (O : Place (Qb p) T.KK) (g g' : X.F) :
    towerPlaceUnderImage T V hD O g = towerPlaceUnderImage T V hD O g' ↔ ∃ v ∈ V, T.MapsPlaceTo₃ (g'⁻¹ * v * g) O O := by
  have hg := mv_img T (hD g) O
  have hg' := mv_img T (hD g') O
  constructor
  · intro h
    have h1 : ∀ z ∈ T.M V, z ∈ (towerPlaceImageByElement T (hD g) O).1 ↔ z ∈ (towerPlaceImageByElement T (hD g') O).1 := fun z hz => by
      have e := congrArg (fun P : Place (Qb p) (T.M V) => (⟨z, hz⟩ : T.M V) ∈ P.1) h
      exact propext_iff.mp e
    obtain ⟨v, hv, hm⟩ := (places_agree_on_fixedField_iff_exists_mv T V hV _ _).mp h1
    refine ⟨v, hv, ?_⟩
    have := place_move_mul T (place_move_mul T hg hm) (place_move_inv T hg')
    rwa [← mul_assoc] at this
  · rintro ⟨v, hv, hm⟩
    have h2 := place_move_mul T (place_move_mul T (place_move_inv T hg) hm) hg'
    have e : g' * (g'⁻¹ * v * g * g⁻¹) = v := by group
    rw [e] at h2
    have h3 := (places_agree_on_fixedField_iff_exists_mv T V hV _ _).mpr ⟨v, hv, h2⟩
    refine Subtype.ext (SetLike.ext fun w => ?_)
    exact h3 w w.2

end
end AbsoluteGrothendieck.W83.TowerRiemannHurwitz₂
