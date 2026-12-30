import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Hyperelliptic.OddOrderFixedPlace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerLevels.Level
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.RatioField.PlaceImages

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.HyperellipticCase
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.GA AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.DE AbsoluteGrothendieck.ClosedSurfaceTowers.TowerLevelForms
  AbsoluteGrothendieck.ClosedSurfaceTowers.RatioFieldCharacters
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}

theorem hy_mem (T : Pre0 A) {V : Subgroup X.F} (hN : V.Normal) {d : X.F} (hd : d ∈ T.D) {z : T.KK}
    (hz : z ∈ T.M V) : T.a d z ∈ T.M V := fun e he => by
  have h1 : d⁻¹ * e * d ∈ T.D := T.D.mul_mem (T.D.mul_mem (T.D.inv_mem hd) he.1) hd
  rw [← deckAction_mul_apply T he.1 hd, show e * d = d * (d⁻¹ * e * d) by group, deckAction_mul_apply T hd h1,
    hz _ ⟨h1, hN.conj_mem' e he.2 d⟩]

def fixedFieldAut (T : Pre0 A) {V : Subgroup X.F} (hN : V.Normal) {d : X.F} (hd : d ∈ T.D) : T.M V ≃ₐ[Qb p] T.M V where
  toFun z := ⟨T.a d z, hy_mem T hN hd z.2⟩
  invFun z := ⟨T.a d⁻¹ z, hy_mem T hN (T.D.inv_mem hd) z.2⟩
  left_inv z := Subtype.ext (deckAction_inv_deckAction₂ hd z)
  right_inv z := Subtype.ext (deckAction_deckAction_inv₂ hd z)
  map_mul' x y := Subtype.ext (by
    show T.a d (x * y) = T.a d x * T.a d y
    simp only [deckAction_eq_act_of_inl_mem T hd, map_mul])
  map_add' x y := Subtype.ext (by
    show T.a d (x + y) = T.a d x + T.a d y
    simp only [deckAction_eq_act_of_inl_mem T hd, map_add])
  commutes' c := Subtype.ext (deckAction_algebraMap_const T hd c)

theorem fixedFieldAut_pow_apply (T : Pre0 A) {V : Subgroup X.F} (hN : V.Normal) {d : X.F} (hd : d ∈ T.D) (n : ℕ) (z : T.M V) :
    (((fixedFieldAut T hN hd ^ n) z : T.M V) : T.KK) = T.a (d ^ n) z := by
  induction n with
  | zero => rw [pow_zero, pow_zero, deckAction_one_apply]; rfl
  | succ n ih => rw [pow_succ', pow_succ', deckAction_mul_apply T hd (T.D.pow_mem hd n), ← ih]; rfl

theorem hy_odd (T : Pre0 A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (hN : V.Normal) {d : X.F}
    (hd : d ∈ T.D) : Odd (orderOf (fixedFieldAut T hN hd)) := by
  obtain ⟨n, hn⟩ := X.hyp.1.2.2.1 V hV hN
  have h1 : fixedFieldAut T hN hd ^ V.index = 1 := AlgEquiv.ext fun z => Subtype.ext (by
    rw [fixedFieldAut_pow_apply]
    exact z.2 _ ⟨T.D.pow_mem hd _, V.pow_index_mem d⟩)
  refine Odd.of_dvd_nat ?_ (orderOf_dvd_of_pow_eq_one h1)
  rw [hn]
  exact ((Fact.out : p.Prime).odd_of_ne_two X.hyp.1.1).pow

theorem mem_of_fixedFieldAut_fixes_place (hG : GaloisTheoryStatement p) (T : Pre A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (hN : V.Normal)
    {d : X.F} (hd : d ∈ T.D) (b : Place (Qb p) (T.M V))
    (h : ∀ z, z ∈ b.1 ↔ fixedFieldAut T.toPre0 hN hd z ∈ b.1) : d ∈ V := by
  obtain ⟨O, hO⟩ := exists_place_over₃ T V b
  have hb : ∀ z : T.M V, z ∈ b.1 ↔ (z : T.KK) ∈ O.1 := fun z => by rw [← hO]; rfl
  obtain ⟨v, hv, h1⟩ := ((hG X A T.toPre0 V hV).2.2.2.2.2.2.1 O (towerPlaceImage T.toPre0 hd O)).mp fun z hz => by
    have h2 := h ((fixedFieldAut T.toPre0 hN hd).symm ⟨z, hz⟩)
    rw [AlgEquiv.apply_symm_apply, hb, hb] at h2
    rw [mem_towerPlaceImage]
    exact h2.symm
  obtain ⟨h2, h3⟩ := moves_place_mul _ (moves_towerPlaceImage T.toPre0 hd O) (moves_place_inv _ h1)
  have h4 := T.cusp O ⟨_, h2⟩ rfl fun z => by rw [← deckAction_eq_act_of_inl_mem T.toPre0 h2]; exact h3 z
  have h5 : v⁻¹ * d = 1 := SemidirectProduct.inl_injective ((congrArg Subtype.val h4).trans (map_one _).symm)
  rw [← inv_mul_eq_one.mp h5]
  exact hv

theorem hy_ne (X : Base p) : ∃ d : X.F, d ≠ 1 := by
  have hg := X.hyp.2.1.1
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  obtain ⟨t, ⟨-, h, -⟩, -⟩ := X.hyp.2.1.2.2 (Multiplicative (ZMod p)) (IsPGroup.of_card (n := 1) (by simp))
    (fun _ => Multiplicative.ofAdd 1) (fun _ => 1) (List.prod_eq_one fun x hx => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      simp)
  refine ⟨X.α ⟨0, by omega⟩, fun e => ?_⟩
  have h1 := h ⟨0, by omega⟩
  rw [show X.α ⟨0, by omega⟩ = 1 from Subtype.ext e, map_one] at h1
  exact one_ne_zero (ofAdd_eq_one.mp h1.symm)

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.HyperellipticCase
