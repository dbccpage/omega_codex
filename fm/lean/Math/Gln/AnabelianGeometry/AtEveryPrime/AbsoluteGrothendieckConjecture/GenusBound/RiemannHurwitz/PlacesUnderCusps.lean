import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.RiemannHurwitz.PlacesUnderCusps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.Malnormality
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.Places
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.RiemannHurwitz.PlaceImages

namespace AbsoluteGrothendieck.W83.TowerRiemannHurwitz₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.GA AbsoluteGrothendieck.CrossedProductTowers.DE

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem mem_D_of_full_atEveryPrime (T : Pre0AtEveryPrime A) (hF : T.Full) : ∀ d, d ∈ T.D := fun d => by
  show SemidirectProduct.inl d ∈ T.E
  rw [hF.1]; trivial

theorem place_stabilizer_conj_iff_atEveryPrime (T : Pre0AtEveryPrime A) {d : X.F} {O O' : Place (Qb p) T.KK} (hd : T.MapsPlaceTo₃ d O O') (h : X.F) :
    T.MapsPlaceTo₃ h O' O' ↔ T.MapsPlaceTo₃ (d⁻¹ * h * d) O O := by
  constructor
  · intro hh
    have := place_move_mul_atEveryPrime T (place_move_mul_atEveryPrime T hd hh) (place_move_inv_atEveryPrime T hd)
    rwa [← mul_assoc] at this
  · intro hh
    have := place_move_mul_atEveryPrime T (place_move_mul_atEveryPrime T (place_move_inv_atEveryPrime T hd) hh) hd
    rwa [show d * (d⁻¹ * h * d * d⁻¹) = h by group] at this

theorem b_img_atEveryPrime (T : Pre0AtEveryPrime A) (hD : ∀ d, d ∈ T.D) (O : Place (Qb p) T.KK) (g : X.F) :
    fixedFieldPlaceAtEveryPrime T ⊤ (towerPlaceImageByElementAtEveryPrime T (hD g) O) = fixedFieldPlaceAtEveryPrime T ⊤ O := by
  refine Subtype.ext (SetLike.ext fun z => ?_)
  show (z : T.KK) ∈ (towerPlaceImageByElementAtEveryPrime T (hD g) O).1 ↔ (z : T.KK) ∈ O.1
  rw [mem_towerPlaceImage_iff_atEveryPrime, towerAction_apply_eq_self_of_mem_fixedField_atEveryPrime (V := ⊤) ⟨hD g⁻¹, Subgroup.mem_top _⟩ (z : T.KK) z.2]

theorem setOf_conj_mem_cyc_eq_atEveryPrime (d x : X.F) : {h : X.F | d⁻¹ * h * d ∈ Cyc x} = (Cyc (d * x * d⁻¹) : Set X.F) := by
  ext h
  rw [Set.mem_ofPred_eq, SetLike.mem_coe, AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries.mem_cyc_conj_iff₂]

theorem cusp_eq_of_place_below_eq_atEveryPrime (T : PreAtEveryPrime A) {c c' : Fin X.n} {O O' : Place (Qb p) T.KK}
    (hO : ∀ d, T.MapsPlaceTo₃ d O O ↔ d ∈ Cyc (X.x c)) (hO' : ∀ d, T.MapsPlaceTo₃ d O' O' ↔ d ∈ Cyc (X.x c'))
    (h : fixedFieldPlaceAtEveryPrime T.toPre0AtEveryPrime ⊤ O = fixedFieldPlaceAtEveryPrime T.toPre0AtEveryPrime ⊤ O') : c = c' := by
  by_contra hne
  have h1 : ∀ z ∈ T.M ⊤, z ∈ O.1 ↔ z ∈ O'.1 := fun z hz =>
    SetLike.ext_iff.mp (congrArg Subtype.val h) ⟨z, hz⟩
  obtain ⟨d, -, hd⟩ := (places_agree_on_fixedField_iff_exists_mv_atEveryPrime T.toPre0AtEveryPrime ⊤ isOpen_univ O O').mp h1
  apply AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.not_conjCyc_cusp_of_ne_atEveryPrime p X.hyp.1.1 X.hyp.2.1 c c' hne
  refine ⟨d, ?_⟩
  have e : (Cyc (X.x c') : Set X.F) = Cyc (d * X.x c * d⁻¹) := by
    rw [← setOf_conj_mem_cyc_eq_atEveryPrime]
    ext g
    rw [SetLike.mem_coe, ← hO', place_stabilizer_conj_iff_atEveryPrime T.toPre0AtEveryPrime hd, hO, Set.mem_ofPred_eq]
  exact SetLike.coe_injective e

theorem stabilizer_trivial_or_over_cusp_atEveryPrime (T : PreAtEveryPrime A) (hF : T.Full) (Oc : Fin X.n → Place (Qb p) T.KK)
    (hOc : ∀ c d, T.MapsPlaceTo₃ d (Oc c) (Oc c) ↔ d ∈ Cyc (X.x c)) (O : Place (Qb p) T.KK) :
    (∀ g, T.MapsPlaceTo₃ g O O → g = 1) ∨ ∃ c, fixedFieldPlaceAtEveryPrime T.toPre0AtEveryPrime ⊤ O = fixedFieldPlaceAtEveryPrime T.toPre0AtEveryPrime ⊤ (Oc c) := by
  have hD := mem_D_of_full_atEveryPrime T.toPre0AtEveryPrime hF
  rcases hF.2.2.2 O with h | ⟨c, t, ht⟩
  · exact Or.inl h
  · right
    refine ⟨c, ?_⟩
    have hm := mv_img_atEveryPrime T.toPre0AtEveryPrime (hD t⁻¹) O
    have e1 : (1 : X.F) * X.x c * 1⁻¹ = X.x c := by group
    have hs : ∀ d, T.MapsPlaceTo₃ d (towerPlaceImageByElementAtEveryPrime T.toPre0AtEveryPrime (hD t⁻¹) O) (towerPlaceImageByElementAtEveryPrime T.toPre0AtEveryPrime (hD t⁻¹) O) ↔
        d ∈ Cyc (1 * X.x c * 1⁻¹) := fun d => by
      rw [place_stabilizer_conj_iff_atEveryPrime T.toPre0AtEveryPrime hm, ht, inv_inv, AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries.mem_cyc_conj_iff₂, e1,
        show t⁻¹ * (t * d * t⁻¹) * t = d by group]
    have hs' : ∀ d, T.MapsPlaceTo₃ d (Oc c) (Oc c) ↔ d ∈ Cyc (1 * X.x c * 1⁻¹) := fun d => by
      rw [hOc, e1]
    have e := (hF.2.2.1 c 1).unique hs hs'
    rw [← e, b_img_atEveryPrime]

end

end AbsoluteGrothendieck.W83.TowerRiemannHurwitz₂
