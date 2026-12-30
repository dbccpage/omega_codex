import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.ActionOnFunctionField
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.PlacesOverCusps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.ActionOnPlaces

namespace AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.CrossedProductTowers.GA AbsoluteGrothendieck.CrossedProductTowers.OM

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (hF : T.Full)

theorem mem_cuspGroupPlace_iff_towerFieldAction_inv_mem_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (c : Fin X.n) (z : T.KK) (hz : z ∈ T.M ⊤) :
    z ∈ (cuspGroupPlaceAtEveryPrime T hF c).1 ↔ towerFieldActionAtEveryPrime T hF.1 f⁻¹ z ∈ (cuspGroupPlaceAtEveryPrime T hF c).1 := by
  obtain ⟨e, he, he1, hσ⟩ := A.marked c
  obtain ⟨t, ht⟩ := hσ f.right
  have hst : ∀ g, T.MapsPlaceTo₃ g (towerPlaceImage₂AtEveryPrime T hF.1 f (cuspGroupPlaceAtEveryPrime T hF c)) (towerPlaceImage₂AtEveryPrime T hF.1 f (cuspGroupPlaceAtEveryPrime T hF c)) ↔
      g ∈ Cyc ((f.left * t) * X.x c * (f.left * t)⁻¹) := by
    intro g
    rw [towerPlaceImage₂_Mv_atEveryPrime, cuspGroupPlace_spec_atEveryPrime, ← mem_cyc_map_iff_symm_mem_cyc (omKAtEveryPrime A f) (continuous_kernelConj₂_atEveryPrime A f) (continuous_kernelConj_symm_atEveryPrime A f), kernelConj_apply_atEveryPrime, ht,
      mem_cyc_conj_iff₃, mem_cyc_conj_iff₃]
    have e2 : (f.left * t)⁻¹ * g * (f.left * t) = t⁻¹ * (f.left⁻¹ * g * f.left) * t := by group
    rw [mem_cyc_apply_unit_iff_atEveryPrime he, he1, mem_cyc_conj_iff₃ (f.left * t), e2]
  have hMv := mv_cuspGroupPlace_of_stabilizer_eq_cyc_conj_atEveryPrime T hF _ c (f.left * t) hst
  have hb := fixedFieldPlace_top_eq_of_mv_atEveryPrime T hF.1 hMv
  have := congrArg (fun b : Place (Qb p) (T.M ⊤) => (⟨z, hz⟩ : T.M ⊤) ∈ b.1) hb
  simpa [fixedFieldPlace_val_atEveryPrime, towerPlaceImage₂_mem_atEveryPrime] using this

theorem towerFieldAction_mem_cuspGroupPlace_iff_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (c : Fin X.n) (z : T.KK) (hz : z ∈ T.M ⊤) :
    towerFieldActionAtEveryPrime T hF.1 f z ∈ (cuspGroupPlaceAtEveryPrime T hF c).1 ↔ z ∈ (cuspGroupPlaceAtEveryPrime T hF c).1 := by
  have := mem_cuspGroupPlace_iff_towerFieldAction_inv_mem_atEveryPrime T hF f⁻¹ c z hz
  rw [inv_inv] at this
  exact this.symm

def fullLevelFieldActionAtEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) : T.M ⊤ ≃+* T.M ⊤ where
  toFun z := ⟨towerFieldActionAtEveryPrime T hF.1 f z, towerFieldAction_M_atEveryPrime T hF.1 f z.2⟩
  invFun z := ⟨towerFieldActionAtEveryPrime T hF.1 f⁻¹ z, towerFieldAction_M_atEveryPrime T hF.1 f⁻¹ z.2⟩
  left_inv z := Subtype.ext (towerFieldAction_inv_atEveryPrime T hF.1 f z)
  right_inv z := Subtype.ext (towerFieldAction_inv2_atEveryPrime T hF.1 f z)
  map_mul' a b := Subtype.ext (map_mul (towerFieldActionAtEveryPrime T hF.1 f) (a : T.KK) b)
  map_add' a b := Subtype.ext (map_add (towerFieldActionAtEveryPrime T hF.1 f) (a : T.KK) b)

theorem fullLevelFieldAction_coe_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (z : T.M ⊤) : (fullLevelFieldActionAtEveryPrime T hF f z : T.KK) = towerFieldActionAtEveryPrime T hF.1 f z := rfl

theorem fullLevelFieldAction_cst_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (s : Qb p) :
    fullLevelFieldActionAtEveryPrime T hF f (algebraMap (Qb p) (T.M ⊤) s) = algebraMap (Qb p) (T.M ⊤) (((f.right : A.G1) : padicAbsGaloisGroup p) s) := by
  apply Subtype.ext
  rw [fullLevelFieldAction_coe_atEveryPrime]
  show towerFieldActionAtEveryPrime T hF.1 f (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK _
  exact towerFieldAction_cst_atEveryPrime T hF.1 f s

theorem fullLevelFieldAction_B_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (c : Fin X.n) (z : T.M ⊤) :
    fullLevelFieldActionAtEveryPrime T hF f z ∈ (cuspBasePlaceAtEveryPrime T hF c).1 ↔ z ∈ (cuspBasePlaceAtEveryPrime T hF c).1 :=
  towerFieldAction_mem_cuspGroupPlace_iff_atEveryPrime T hF f c z z.2

end

end AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
