import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.ThreePointCoordinate
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.SemidirectConjugation

namespace AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.CrossedProductTowers.GA AbsoluteGrothendieck.CrossedProductTowers.OM
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem apply_ofAdd_mem_cyc_apply_one {e : Multiplicative ℤ_[p] →* X.F} (he : Continuous e) (u : ℤ_[p]) :
    e (Multiplicative.ofAdd u) ∈ Cyc (e (Multiplicative.ofAdd 1)) := by
  refine PadicInt.denseRange_natCast.induction_on (p := fun u => e (Multiplicative.ofAdd u) ∈
    Cyc (e (Multiplicative.ofAdd 1))) u ?_ ?_
  · exact (Subgroup.isClosed_topologicalClosure _).preimage (he.comp continuous_ofAdd)
  · intro n
    apply Subgroup.le_topologicalClosure
    refine ⟨n, ?_⟩
    simp only [zpow_natCast]
    rw [← map_pow, ← ofAdd_nsmul, nsmul_one]

theorem mem_cyc_apply_unit_iff {e : Multiplicative ℤ_[p] →* X.F} (he : Continuous e) (u : ℤ_[p]ˣ) (g : X.F) :
    g ∈ Cyc (e (Multiplicative.ofAdd (u : ℤ_[p]))) ↔ g ∈ Cyc (e (Multiplicative.ofAdd 1)) := by
  constructor
  · exact fun h => cyc_le_cyc_of_mem₃ (apply_ofAdd_mem_cyc_apply_one he _) h
  · intro h
    refine cyc_le_cyc_of_mem₃ ?_ h
    let e' : Multiplicative ℤ_[p] →* X.F := e.comp (AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft (u : ℤ_[p])))
    have he' : Continuous e' := he.comp (continuous_ofAdd.comp
      ((continuous_const.mul continuous_id).comp continuous_toAdd))
    have := apply_ofAdd_mem_cyc_apply_one he' ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
    simp only [e', MonoidHom.comp_apply] at this
    convert this using 2
    · exact congrArg e (congrArg Multiplicative.ofAdd (mul_one (u : ℤ_[p])).symm)
    · exact congrArg Multiplicative.ofAdd (Units.mul_inv u).symm

variable (T : Pre0 A) (hE : T.E = ⊤)

def towerFieldAction (f : ArithSemidirectProduct₂ A) : RingAut T.KK := T.act ⟨f, hE ▸ Subgroup.mem_top f⟩

theorem towerFieldAction_mul (f g : ArithSemidirectProduct₂ A) (z : T.KK) : towerFieldAction T hE (f * g) z = towerFieldAction T hE f (towerFieldAction T hE g z) := by
  have : (⟨f * g, hE ▸ Subgroup.mem_top _⟩ : T.E) = ⟨f, hE ▸ Subgroup.mem_top f⟩ * ⟨g, hE ▸ Subgroup.mem_top g⟩ := rfl
  rw [towerFieldAction, this, map_mul]; rfl

theorem towerFieldAction_inl (d : X.F) (z : T.KK) : towerFieldAction T hE (SemidirectProduct.inl d) z = lnA T hE d z := rfl

theorem towerFieldAction_inv (f : ArithSemidirectProduct₂ A) (z : T.KK) : towerFieldAction T hE f⁻¹ (towerFieldAction T hE f z) = z := by
  rw [← towerFieldAction_mul, inv_mul_cancel]
  show T.act 1 z = z
  rw [map_one]; rfl

theorem towerFieldAction_inv2 (f : ArithSemidirectProduct₂ A) (z : T.KK) : towerFieldAction T hE f (towerFieldAction T hE f⁻¹ z) = z := by
  have := towerFieldAction_inv T hE f⁻¹ z
  rwa [inv_inv] at this

theorem towerFieldAction_cst (f : ArithSemidirectProduct₂ A) (s : Qb p) :
    towerFieldAction T hE f (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK (((f.right : A.G1) : padicAbsGaloisGroup p) s) :=
  T.semi _ s

theorem towerFieldAction_conj (f : ArithSemidirectProduct₂ A) (d : X.F) (z : T.KK) :
    towerFieldAction T hE f (lnA T hE d z) = lnA T hE (omK A f d) (towerFieldAction T hE f z) := by
  rw [← towerFieldAction_inl, ← towerFieldAction_mul, ← towerFieldAction_inl, ← towerFieldAction_mul]
  congr 1
  rw [← conj_inl_eq_inl_kernelConj A f d, inv_mul_cancel_right]

theorem omK_inv_apply (f : ArithSemidirectProduct₂ A) (v : X.F) : omK A f⁻¹ v = (omK A f).symm v := by
  apply (arithSemidirect_inl_injective (A := A))
  rw [← conj_inl_eq_inl_kernelConj A f⁻¹ v, ← inv_conj_inl_eq_inl_kernelConj_symm A f v, inv_inv]

theorem towerFieldAction_M (f : ArithSemidirectProduct₂ A) {z : T.KK} (hz : z ∈ T.M ⊤) : towerFieldAction T hE f z ∈ T.M ⊤ := by
  rw [mem_fixedField_iff_lineAction T hE] at hz ⊢
  intro d _
  have h := towerFieldAction_conj T hE f ((omK A f).symm d) z
  rw [MulEquiv.apply_symm_apply, hz _ (Subgroup.mem_top _)] at h
  exact h.symm

def towerPlaceImage₂ (f : ArithSemidirectProduct₂ A) (O : Place (Qb p) T.KK) : Place (Qb p) T.KK :=
  ⟨O.1.comap (towerFieldAction T hE f⁻¹).toRingHom, fun c => by
    show towerFieldAction T hE f⁻¹ _ ∈ O.1
    rw [towerFieldAction_cst]
    exact O.2.1 _, fun h => O.2.2 (eq_top_iff.2 fun z _ => by
      have : towerFieldAction T hE f z ∈ O.1.comap (towerFieldAction T hE f⁻¹).toRingHom := by
        rw [h]; exact ValuationSubring.mem_top _
      change towerFieldAction T hE f⁻¹ _ ∈ O.1 at this
      rwa [towerFieldAction_inv] at this)⟩

theorem towerPlaceImage₂_mem (f : ArithSemidirectProduct₂ A) (O : Place (Qb p) T.KK) (z : T.KK) :
    z ∈ (towerPlaceImage₂ T hE f O).1 ↔ towerFieldAction T hE f⁻¹ z ∈ O.1 := Iff.rfl

theorem towerPlaceImage₂_Mv (f : ArithSemidirectProduct₂ A) (O : Place (Qb p) T.KK) (g : X.F) :
    T.MapsPlaceTo₃ g (towerPlaceImage₂ T hE f O) (towerPlaceImage₂ T hE f O) ↔ T.MapsPlaceTo₃ ((omK A f).symm g) O O := by
  rw [moves_place_iff_lineAction T hE, moves_place_iff_lineAction T hE]
  simp only [towerPlaceImage₂_mem, towerFieldAction_conj, omK_inv_apply]
  constructor
  · intro h y
    have := h (towerFieldAction T hE f y)
    rwa [towerFieldAction_inv] at this
  · intro h z
    exact h _

end
end AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
