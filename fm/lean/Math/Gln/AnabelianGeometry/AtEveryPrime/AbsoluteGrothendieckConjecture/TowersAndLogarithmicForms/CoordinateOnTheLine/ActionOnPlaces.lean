import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.ActionOnPlaces
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ProjectiveLine.Embedding
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.SemidirectConjugation

namespace AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.CrossedProductTowers.GA AbsoluteGrothendieck.CrossedProductTowers.OM

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem apply_ofAdd_mem_cyc_apply_one_atEveryPrime {e : Multiplicative ℤ_[p] →* X.F} (he : Continuous e) (u : ℤ_[p]) :
    e (Multiplicative.ofAdd u) ∈ Cyc (e (Multiplicative.ofAdd 1)) := by
  refine PadicInt.denseRange_natCast.induction_on (p := fun u => e (Multiplicative.ofAdd u) ∈
    Cyc (e (Multiplicative.ofAdd 1))) u ?_ ?_
  · exact (Subgroup.isClosed_topologicalClosure _).preimage (he.comp continuous_ofAdd)
  · intro n
    apply Subgroup.le_topologicalClosure
    refine ⟨n, ?_⟩
    simp only [zpow_natCast]
    rw [← map_pow, ← ofAdd_nsmul, nsmul_one]

theorem mem_cyc_apply_unit_iff_atEveryPrime {e : Multiplicative ℤ_[p] →* X.F} (he : Continuous e) (u : ℤ_[p]ˣ) (g : X.F) :
    g ∈ Cyc (e (Multiplicative.ofAdd (u : ℤ_[p]))) ↔ g ∈ Cyc (e (Multiplicative.ofAdd 1)) := by
  constructor
  · exact fun h => cyc_le_cyc_of_mem₃ (apply_ofAdd_mem_cyc_apply_one_atEveryPrime he _) h
  · intro h
    refine cyc_le_cyc_of_mem₃ ?_ h
    let e' : Multiplicative ℤ_[p] →* X.F := e.comp (AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft (u : ℤ_[p])))
    have he' : Continuous e' := he.comp (continuous_ofAdd.comp
      ((continuous_const.mul continuous_id).comp continuous_toAdd))
    have := apply_ofAdd_mem_cyc_apply_one_atEveryPrime he' ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
    simp only [e', MonoidHom.comp_apply] at this
    convert this using 2
    · exact congrArg e (congrArg Multiplicative.ofAdd (mul_one (u : ℤ_[p])).symm)
    · exact congrArg Multiplicative.ofAdd (Units.mul_inv u).symm
variable (T : Pre0AtEveryPrime A) (hE : T.E = ⊤)

def towerFieldActionAtEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) : RingAut T.KK := T.act ⟨f, hE ▸ Subgroup.mem_top f⟩

theorem towerFieldAction_mul_atEveryPrime (f g : ArithSemidirectProduct₂AtEveryPrime A) (z : T.KK) : towerFieldActionAtEveryPrime T hE (f * g) z = towerFieldActionAtEveryPrime T hE f (towerFieldActionAtEveryPrime T hE g z) := by
  have : (⟨f * g, hE ▸ Subgroup.mem_top _⟩ : T.E) = ⟨f, hE ▸ Subgroup.mem_top f⟩ * ⟨g, hE ▸ Subgroup.mem_top g⟩ := rfl
  rw [towerFieldActionAtEveryPrime, this, map_mul]; rfl

theorem towerFieldAction_inl_atEveryPrime (d : X.F) (z : T.KK) : towerFieldActionAtEveryPrime T hE (SemidirectProduct.inl d) z = lnAAtEveryPrime T hE d z := rfl

theorem towerFieldAction_inv_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (z : T.KK) : towerFieldActionAtEveryPrime T hE f⁻¹ (towerFieldActionAtEveryPrime T hE f z) = z := by
  rw [← towerFieldAction_mul_atEveryPrime, inv_mul_cancel]
  show T.act 1 z = z
  rw [map_one]; rfl

theorem towerFieldAction_inv2_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (z : T.KK) : towerFieldActionAtEveryPrime T hE f (towerFieldActionAtEveryPrime T hE f⁻¹ z) = z := by
  have := towerFieldAction_inv_atEveryPrime T hE f⁻¹ z
  rwa [inv_inv] at this

theorem towerFieldAction_cst_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (s : Qb p) :
    towerFieldActionAtEveryPrime T hE f (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK (((f.right : A.G1) : padicAbsGaloisGroup p) s) :=
  T.semi _ s

theorem towerFieldAction_conj_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (d : X.F) (z : T.KK) :
    towerFieldActionAtEveryPrime T hE f (lnAAtEveryPrime T hE d z) = lnAAtEveryPrime T hE (omKAtEveryPrime A f d) (towerFieldActionAtEveryPrime T hE f z) := by
  rw [← towerFieldAction_inl_atEveryPrime, ← towerFieldAction_mul_atEveryPrime, ← towerFieldAction_inl_atEveryPrime, ← towerFieldAction_mul_atEveryPrime]
  congr 1
  rw [← conj_inl_eq_inl_kernelConj_atEveryPrime A f d, inv_mul_cancel_right]

theorem omK_inv_apply_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (v : X.F) : omKAtEveryPrime A f⁻¹ v = (omKAtEveryPrime A f).symm v := by
  apply (arithSemidirect_inl_injective_atEveryPrime (A := A))
  rw [← conj_inl_eq_inl_kernelConj_atEveryPrime A f⁻¹ v, ← inv_conj_inl_eq_inl_kernelConj_symm_atEveryPrime A f v, inv_inv]

theorem towerFieldAction_M_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) {z : T.KK} (hz : z ∈ T.M ⊤) : towerFieldActionAtEveryPrime T hE f z ∈ T.M ⊤ := by
  rw [mem_fixedField_iff_lineAction_atEveryPrime T hE] at hz ⊢
  intro d _
  have h := towerFieldAction_conj_atEveryPrime T hE f ((omKAtEveryPrime A f).symm d) z
  rw [MulEquiv.apply_symm_apply, hz _ (Subgroup.mem_top _)] at h
  exact h.symm

def towerPlaceImage₂AtEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (O : Place (Qb p) T.KK) : Place (Qb p) T.KK :=
  ⟨O.1.comap (towerFieldActionAtEveryPrime T hE f⁻¹).toRingHom, fun c => by
    show towerFieldActionAtEveryPrime T hE f⁻¹ _ ∈ O.1
    rw [towerFieldAction_cst_atEveryPrime]
    exact O.2.1 _, fun h => O.2.2 (eq_top_iff.2 fun z _ => by
      have : towerFieldActionAtEveryPrime T hE f z ∈ O.1.comap (towerFieldActionAtEveryPrime T hE f⁻¹).toRingHom := by
        rw [h]; exact ValuationSubring.mem_top _
      change towerFieldActionAtEveryPrime T hE f⁻¹ _ ∈ O.1 at this
      rwa [towerFieldAction_inv_atEveryPrime] at this)⟩

theorem towerPlaceImage₂_mem_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (O : Place (Qb p) T.KK) (z : T.KK) :
    z ∈ (towerPlaceImage₂AtEveryPrime T hE f O).1 ↔ towerFieldActionAtEveryPrime T hE f⁻¹ z ∈ O.1 := Iff.rfl

theorem towerPlaceImage₂_Mv_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (O : Place (Qb p) T.KK) (g : X.F) :
    T.MapsPlaceTo₃ g (towerPlaceImage₂AtEveryPrime T hE f O) (towerPlaceImage₂AtEveryPrime T hE f O) ↔ T.MapsPlaceTo₃ ((omKAtEveryPrime A f).symm g) O O := by
  rw [moves_place_iff_lineAction_atEveryPrime T hE, moves_place_iff_lineAction_atEveryPrime T hE]
  simp only [towerPlaceImage₂_mem_atEveryPrime, towerFieldAction_conj_atEveryPrime, omK_inv_apply_atEveryPrime]
  constructor
  · intro h y
    have := h (towerFieldActionAtEveryPrime T hE f y)
    rwa [towerFieldAction_inv_atEveryPrime] at this
  · intro h z
    exact h _

end

end AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
