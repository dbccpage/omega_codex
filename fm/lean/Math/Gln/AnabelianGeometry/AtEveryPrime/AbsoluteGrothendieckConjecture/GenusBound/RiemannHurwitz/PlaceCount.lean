import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.RiemannHurwitz.PlaceCount
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.RiemannHurwitz.PlaceFibres
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.Statement

namespace AbsoluteGrothendieck.W83.TowerRiemannHurwitz₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.GA AbsoluteGrothendieck.CrossedProductTowers.DE

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem place_move_one_atEveryPrime (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK) : T.MapsPlaceTo₃ 1 O O :=
  ⟨T.D.one_mem, fun z => by rw [towerAction_one_apply_atEveryPrime]⟩

theorem ncard_towerPlacesOver_eq_index_atEveryPrime (T : PreAtEveryPrime A) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) (hD : ∀ d, d ∈ T.D)
    (O : Place (Qb p) T.KK) (hfree : ∀ g, T.MapsPlaceTo₃ g O O → g = 1) :
    (towerPlacesOverAtEveryPrime T.toPre0AtEveryPrime V (fixedFieldPlaceAtEveryPrime T.toPre0AtEveryPrime ⊤ O)).ncard = V.index := by
  have key : ∀ a b : X.F, towerPlaceUnderImageAtEveryPrime T.toPre0AtEveryPrime V hD O a = towerPlaceUnderImageAtEveryPrime T.toPre0AtEveryPrime V hD O b ↔ b * a⁻¹ ∈ V := by
    intro a b
    rw [towerPlaceUnderImage_eq_atEveryPrime T.toPre0AtEveryPrime V hV hD]
    constructor
    · rintro ⟨v, hv, hm⟩
      have h1 := hfree _ hm
      have e : v = b * a⁻¹ := calc
        v = b * (b⁻¹ * v * a) * a⁻¹ := by group
        _ = b * a⁻¹ := by rw [h1, mul_one]
      exact e ▸ hv
    · intro h
      refine ⟨b * a⁻¹, h, ?_⟩
      rw [show b⁻¹ * (b * a⁻¹) * a = 1 by group]
      exact place_move_one_atEveryPrime T.toPre0AtEveryPrime O
  let S := towerPlacesOverAtEveryPrime T.toPre0AtEveryPrime V (fixedFieldPlaceAtEveryPrime T.toPre0AtEveryPrime ⊤ O)
  let f : Quotient (QuotientGroup.rightRel V) → S :=
    Quotient.lift (fun g => ⟨towerPlaceUnderImageAtEveryPrime T.toPre0AtEveryPrime V hD O g, towerPlaceUnderImage_mem_atEveryPrime T.toPre0AtEveryPrime V hD O g⟩)
      (fun a b hab => Subtype.ext ((key a b).mpr (QuotientGroup.rightRel_apply.mp hab)))
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      induction x using Quotient.inductionOn
      induction y using Quotient.inductionOn
      exact Quotient.sound (QuotientGroup.rightRel_apply.mpr ((key _ _).mp (congrArg Subtype.val hxy)))
    · rintro ⟨V', hV'⟩
      obtain ⟨g, hg⟩ := towerPlaceUnderImage_surj_atEveryPrime T V hD O hV'
      exact ⟨Quotient.mk _ g, Subtype.ext hg⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hf),
    Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel V)]
  rfl

theorem card_cusp_atEveryPrime (T : PreAtEveryPrime A) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) (hD : ∀ d, d ∈ T.D)
    (O : Place (Qb p) T.KK) {N : ℕ} (cc : Fin N → Fin X.n) (t : Fin N → X.F) (c : Fin X.n)
    (hO : ∀ d, T.MapsPlaceTo₃ d O O ↔ d ∈ Cyc (X.x c)) (hC : RepresentsCuspsAtEveryPrime X V cc t) :
    (towerPlacesOverAtEveryPrime T.toPre0AtEveryPrime V (fixedFieldPlaceAtEveryPrime T.toPre0AtEveryPrime ⊤ O)).ncard = (Finset.univ.filter fun i => cc i = c).card := by
  let S := towerPlacesOverAtEveryPrime T.toPre0AtEveryPrime V (fixedFieldPlaceAtEveryPrime T.toPre0AtEveryPrime ⊤ O)
  let f : {i // cc i = c} → S := fun i => ⟨towerPlaceUnderImageAtEveryPrime T.toPre0AtEveryPrime V hD O (t i), towerPlaceUnderImage_mem_atEveryPrime T.toPre0AtEveryPrime V hD O _⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      obtain ⟨v, hv, hm⟩ := (towerPlaceUnderImage_eq_atEveryPrime T.toPre0AtEveryPrime V hV hD O _ _).mp (congrArg Subtype.val hij)
      have hs := (hO _).mp hm
      refine Subtype.ext ((hC c (t i)).unique ⟨hi, 1, V.one_mem, 1, (Cyc (X.x c)).one_mem, by group⟩
        ⟨hj, v⁻¹, V.inv_mem hv, _, hs, by group⟩)
    · rintro ⟨V', hV'⟩
      obtain ⟨g, hg⟩ := towerPlaceUnderImage_surj_atEveryPrime T V hD O hV'
      obtain ⟨k, ⟨hk, v, hv, s, hs, hg'⟩, -⟩ := hC c g
      refine ⟨⟨k, hk⟩, Subtype.ext ?_⟩
      show towerPlaceUnderImageAtEveryPrime T.toPre0AtEveryPrime V hD O (t k) = V'
      rw [← hg]
      refine (towerPlaceUnderImage_eq_atEveryPrime T.toPre0AtEveryPrime V hV hD O _ _).mpr ⟨v, hv, (hO _).mpr ?_⟩
      rw [hg', show (v * t k * s)⁻¹ * v * t k = s⁻¹ by group]
      exact (Cyc (X.x c)).inv_mem hs
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card,
    Fintype.card_subtype]

end

end AbsoluteGrothendieck.W83.TowerRiemannHurwitz₂
