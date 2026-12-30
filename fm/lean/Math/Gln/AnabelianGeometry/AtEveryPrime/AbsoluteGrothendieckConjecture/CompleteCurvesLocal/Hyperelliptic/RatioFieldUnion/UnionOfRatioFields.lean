import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Hyperelliptic.RatioFieldUnion.Part01
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Classes
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.RatioField.PlaceImages
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerLevels.RegularForms

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.HyperellipticCase
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.GA AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.DE AbsoluteGrothendieck.ClosedSurfaceTowers.TowerLevelForms
  AbsoluteGrothendieck.ClosedSurfaceTowers.RatioFieldCharacters
open AbsoluteGrothendieck.L0 (Qb)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem hy_mem_atEveryPrime (T : Pre0AtEveryPrime A) {V : Subgroup X.F} (hN : V.Normal) {d : X.F} (hd : d ∈ T.D) {z : T.KK}
    (hz : z ∈ T.M V) : T.a d z ∈ T.M V := fun e he => by
  have h1 : d⁻¹ * e * d ∈ T.D := T.D.mul_mem (T.D.mul_mem (T.D.inv_mem hd) he.1) hd
  rw [← deckAction_mul_apply_atEveryPrime T he.1 hd, show e * d = d * (d⁻¹ * e * d) by group, deckAction_mul_apply_atEveryPrime T hd h1,
    hz _ ⟨h1, hN.conj_mem' e he.2 d⟩]

def fixedFieldAutAtEveryPrime (T : Pre0AtEveryPrime A) {V : Subgroup X.F} (hN : V.Normal) {d : X.F} (hd : d ∈ T.D) : T.M V ≃ₐ[Qb p] T.M V where
  toFun z := ⟨T.a d z, hy_mem_atEveryPrime T hN hd z.2⟩
  invFun z := ⟨T.a d⁻¹ z, hy_mem_atEveryPrime T hN (T.D.inv_mem hd) z.2⟩
  left_inv z := Subtype.ext (deckAction_inv_deckAction₂_atEveryPrime hd z)
  right_inv z := Subtype.ext (deckAction_deckAction_inv₂_atEveryPrime hd z)
  map_mul' x y := Subtype.ext (by
    show T.a d (x * y) = T.a d x * T.a d y
    simp only [deckAction_eq_act_of_inl_mem_atEveryPrime T hd, map_mul])
  map_add' x y := Subtype.ext (by
    show T.a d (x + y) = T.a d x + T.a d y
    simp only [deckAction_eq_act_of_inl_mem_atEveryPrime T hd, map_add])
  commutes' c := Subtype.ext (deckAction_algebraMap_const_atEveryPrime T hd c)

theorem fixedFieldAut_pow_apply_atEveryPrime (T : Pre0AtEveryPrime A) {V : Subgroup X.F} (hN : V.Normal) {d : X.F} (hd : d ∈ T.D) (n : ℕ) (z : T.M V) :
    (((fixedFieldAutAtEveryPrime T hN hd ^ n) z : T.M V) : T.KK) = T.a (d ^ n) z := by
  induction n with
  | zero => rw [pow_zero, pow_zero, deckAction_one_apply_atEveryPrime]; rfl
  | succ n ih => rw [pow_succ', pow_succ', deckAction_mul_apply_atEveryPrime T hd (T.D.pow_mem hd n), ← ih]; rfl

theorem mem_of_fixedFieldAut_fixes_place_atEveryPrime (hG : GaloisTheoryStatementAtEveryPrime p) (T : PreAtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (hN : V.Normal)
    {d : X.F} (hd : d ∈ T.D) (b : Place (Qb p) (T.M V))
    (h : ∀ z, z ∈ b.1 ↔ fixedFieldAutAtEveryPrime T.toPre0AtEveryPrime hN hd z ∈ b.1) : d ∈ V := by
  obtain ⟨O, hO⟩ := exists_place_over₃_atEveryPrime T V b
  have hb : ∀ z : T.M V, z ∈ b.1 ↔ (z : T.KK) ∈ O.1 := fun z => by rw [← hO]; rfl
  obtain ⟨v, hv, h1⟩ := ((hG X A T.toPre0AtEveryPrime V hV).2.2.2.2.2.2.1 O (towerPlaceImageAtEveryPrime T.toPre0AtEveryPrime hd O)).mp fun z hz => by
    have h2 := h ((fixedFieldAutAtEveryPrime T.toPre0AtEveryPrime hN hd).symm ⟨z, hz⟩)
    rw [AlgEquiv.apply_symm_apply, hb, hb] at h2
    rw [mem_towerPlaceImage_atEveryPrime]
    exact h2.symm
  obtain ⟨h2, h3⟩ := moves_place_mul_atEveryPrime _ (moves_towerPlaceImage_atEveryPrime T.toPre0AtEveryPrime hd O) (moves_place_inv_atEveryPrime _ h1)
  have h4 := T.cusp O ⟨_, h2⟩ rfl fun z => by rw [← deckAction_eq_act_of_inl_mem_atEveryPrime T.toPre0AtEveryPrime h2]; exact h3 z
  have h5 : v⁻¹ * d = 1 := SemidirectProduct.inl_injective ((congrArg Subtype.val h4).trans (map_one _).symm)
  rw [← inv_mul_eq_one.mp h5]
  exact hv

theorem exists_sq_ne_one_atEveryPrime (X : BaseAtEveryPrime p) : ∃ d : X.F, d ^ 2 ≠ 1 := by
  have hg := X.hyp.2.1.1
  obtain ⟨l, hl, h⟩ := AbsoluteGrothendieck.SecondMomentDistributions.MM.exists_isHom_of_isAbelianPPowerBasis p (AbsoluteGrothendieck.SecondMomentDistributions.MM.gen_of_surf p X.hyp.2.1) fun _ => (1 : ℤ_[p])
  refine ⟨X.α ⟨0, by omega⟩, fun e => ?_⟩
  have h1 : l (X.α ⟨0, by omega⟩) = 1 := h (.inl _)
  have h2 := hl.2 (X.α ⟨0, by omega⟩) trivial (X.α ⟨0, by omega⟩) trivial
  have h3 := hl.2 1 trivial 1 trivial
  rw [← sq, e, h1] at h2
  rw [mul_one, h2] at h3
  norm_num at h3

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.HyperellipticCase
