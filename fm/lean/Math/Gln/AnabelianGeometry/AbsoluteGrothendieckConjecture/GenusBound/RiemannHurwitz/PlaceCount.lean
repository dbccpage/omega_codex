import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.RiemannHurwitz.PlaceFibres

namespace AbsoluteGrothendieck.W83.TowerRiemannHurwitz₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.GA AbsoluteGrothendieck.CrossedProductTowers.DE
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem place_move_one (T : Pre0 A) (O : Place (Qb p) T.KK) : T.MapsPlaceTo₃ 1 O O :=
  ⟨T.D.one_mem, fun z => by rw [towerAction_one_apply]⟩

theorem ncard_towerPlacesOver_eq_index (T : Pre A) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) (hD : ∀ d, d ∈ T.D)
    (O : Place (Qb p) T.KK) (hfree : ∀ g, T.MapsPlaceTo₃ g O O → g = 1) :
    (towerPlacesOver T.toPre0 V (fixedFieldPlace T.toPre0 ⊤ O)).ncard = V.index := by
  have key : ∀ a b : X.F, towerPlaceUnderImage T.toPre0 V hD O a = towerPlaceUnderImage T.toPre0 V hD O b ↔ b * a⁻¹ ∈ V := by
    intro a b
    rw [towerPlaceUnderImage_eq T.toPre0 V hV hD]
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
      exact place_move_one T.toPre0 O
  let S := towerPlacesOver T.toPre0 V (fixedFieldPlace T.toPre0 ⊤ O)
  let f : Quotient (QuotientGroup.rightRel V) → S :=
    Quotient.lift (fun g => ⟨towerPlaceUnderImage T.toPre0 V hD O g, towerPlaceUnderImage_mem T.toPre0 V hD O g⟩)
      (fun a b hab => Subtype.ext ((key a b).mpr (QuotientGroup.rightRel_apply.mp hab)))
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      induction x using Quotient.inductionOn
      induction y using Quotient.inductionOn
      exact Quotient.sound (QuotientGroup.rightRel_apply.mpr ((key _ _).mp (congrArg Subtype.val hxy)))
    · rintro ⟨V', hV'⟩
      obtain ⟨g, hg⟩ := towerPlaceUnderImage_surj T V hD O hV'
      exact ⟨Quotient.mk _ g, Subtype.ext hg⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hf),
    Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel V)]
  rfl

theorem card_cusp (T : Pre A) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) (hD : ∀ d, d ∈ T.D)
    (O : Place (Qb p) T.KK) {N : ℕ} (cc : Fin N → Fin X.n) (t : Fin N → X.F) (c : Fin X.n)
    (hO : ∀ d, T.MapsPlaceTo₃ d O O ↔ d ∈ Cyc (X.x c)) (hC : RepresentsCusps X V cc t) :
    (towerPlacesOver T.toPre0 V (fixedFieldPlace T.toPre0 ⊤ O)).ncard = (Finset.univ.filter fun i => cc i = c).card := by
  let S := towerPlacesOver T.toPre0 V (fixedFieldPlace T.toPre0 ⊤ O)
  let f : {i // cc i = c} → S := fun i => ⟨towerPlaceUnderImage T.toPre0 V hD O (t i), towerPlaceUnderImage_mem T.toPre0 V hD O _⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      obtain ⟨v, hv, hm⟩ := (towerPlaceUnderImage_eq T.toPre0 V hV hD O _ _).mp (congrArg Subtype.val hij)
      have hs := (hO _).mp hm
      refine Subtype.ext ((hC c (t i)).unique ⟨hi, 1, V.one_mem, 1, (Cyc (X.x c)).one_mem, by group⟩
        ⟨hj, v⁻¹, V.inv_mem hv, _, hs, by group⟩)
    · rintro ⟨V', hV'⟩
      obtain ⟨g, hg⟩ := towerPlaceUnderImage_surj T V hD O hV'
      obtain ⟨k, ⟨hk, v, hv, s, hs, hg'⟩, -⟩ := hC c g
      refine ⟨⟨k, hk⟩, Subtype.ext ?_⟩
      show towerPlaceUnderImage T.toPre0 V hD O (t k) = V'
      rw [← hg]
      refine (towerPlaceUnderImage_eq T.toPre0 V hV hD O _ _).mpr ⟨v, hv, (hO _).mpr ?_⟩
      rw [hg', show (v * t k * s)⁻¹ * v * t k = s⁻¹ by group]
      exact (Cyc (X.x c)).inv_mem hs
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card,
    Fintype.card_subtype]

end
end AbsoluteGrothendieck.W83.TowerRiemannHurwitz₂
