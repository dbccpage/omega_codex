import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.ActionOnPlaces

namespace AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.CrossedProductTowers.GA AbsoluteGrothendieck.CrossedProductTowers.OM
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} (T : Pre0 A) (hF : T.Full)

theorem mem_cuspGroupPlace_iff_towerFieldAction_inv_mem (f : ArithSemidirectProduct₂ A) (c : Fin X.n) (z : T.KK) (hz : z ∈ T.M ⊤) :
    z ∈ (cuspGroupPlace T hF c).1 ↔ towerFieldAction T hF.1 f⁻¹ z ∈ (cuspGroupPlace T hF c).1 := by
  obtain ⟨e, he, he1, hσ⟩ := A.marked c
  obtain ⟨t, ht⟩ := hσ f.right
  have hst : ∀ g, T.MapsPlaceTo₃ g (towerPlaceImage₂ T hF.1 f (cuspGroupPlace T hF c)) (towerPlaceImage₂ T hF.1 f (cuspGroupPlace T hF c)) ↔
      g ∈ Cyc ((f.left * t) * X.x c * (f.left * t)⁻¹) := by
    intro g
    rw [towerPlaceImage₂_Mv, cuspGroupPlace_spec, ← mem_cyc_map_iff_symm_mem_cyc (omK A f) (continuous_kernelConj₂ A f) (continuous_kernelConj_symm A f), kernelConj_apply, ht,
      mem_cyc_conj_iff₃, mem_cyc_conj_iff₃]
    have e2 : (f.left * t)⁻¹ * g * (f.left * t) = t⁻¹ * (f.left⁻¹ * g * f.left) * t := by group
    rw [mem_cyc_apply_unit_iff he, he1, mem_cyc_conj_iff₃ (f.left * t), e2]
  have hMv := mv_cuspGroupPlace_of_stabilizer_eq_cyc_conj T hF _ c (f.left * t) hst
  have hb := fixedFieldPlace_top_eq_of_mv T hF.1 hMv
  have := congrArg (fun b : Place (Qb p) (T.M ⊤) => (⟨z, hz⟩ : T.M ⊤) ∈ b.1) hb
  simpa [fixedFieldPlace_val, towerPlaceImage₂_mem] using this

theorem towerFieldAction_mem_cuspGroupPlace_iff (f : ArithSemidirectProduct₂ A) (c : Fin X.n) (z : T.KK) (hz : z ∈ T.M ⊤) :
    towerFieldAction T hF.1 f z ∈ (cuspGroupPlace T hF c).1 ↔ z ∈ (cuspGroupPlace T hF c).1 := by
  have := mem_cuspGroupPlace_iff_towerFieldAction_inv_mem T hF f⁻¹ c z hz
  rw [inv_inv] at this
  exact this.symm

def fullLevelFieldAction (f : ArithSemidirectProduct₂ A) : T.M ⊤ ≃+* T.M ⊤ where
  toFun z := ⟨towerFieldAction T hF.1 f z, towerFieldAction_M T hF.1 f z.2⟩
  invFun z := ⟨towerFieldAction T hF.1 f⁻¹ z, towerFieldAction_M T hF.1 f⁻¹ z.2⟩
  left_inv z := Subtype.ext (towerFieldAction_inv T hF.1 f z)
  right_inv z := Subtype.ext (towerFieldAction_inv2 T hF.1 f z)
  map_mul' a b := Subtype.ext (map_mul (towerFieldAction T hF.1 f) (a : T.KK) b)
  map_add' a b := Subtype.ext (map_add (towerFieldAction T hF.1 f) (a : T.KK) b)

theorem fullLevelFieldAction_coe (f : ArithSemidirectProduct₂ A) (z : T.M ⊤) : (fullLevelFieldAction T hF f z : T.KK) = towerFieldAction T hF.1 f z := rfl

theorem fullLevelFieldAction_cst (f : ArithSemidirectProduct₂ A) (s : Qb p) :
    fullLevelFieldAction T hF f (algebraMap (Qb p) (T.M ⊤) s) = algebraMap (Qb p) (T.M ⊤) (((f.right : A.G1) : padicAbsGaloisGroup p) s) := by
  apply Subtype.ext
  rw [fullLevelFieldAction_coe]
  show towerFieldAction T hF.1 f (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK _
  exact towerFieldAction_cst T hF.1 f s

theorem fullLevelFieldAction_B (f : ArithSemidirectProduct₂ A) (c : Fin X.n) (z : T.M ⊤) :
    fullLevelFieldAction T hF f z ∈ (cuspBasePlace T hF c).1 ↔ z ∈ (cuspBasePlace T hF c).1 :=
  towerFieldAction_mem_cuspGroupPlace_iff T hF f c z z.2

end
end AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
