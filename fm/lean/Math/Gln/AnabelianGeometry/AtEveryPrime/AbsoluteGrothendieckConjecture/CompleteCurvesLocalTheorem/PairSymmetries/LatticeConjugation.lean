import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PairSymmetries.LatticeConjugation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PairSymmetries.ClosedGroupPair

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.W72.Sex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p}

theorem isHom_ab_and_ab_surjective_atEveryPrime (M : ModAtEveryPrime X) : (∀ i, IsHom p M.V fun y => M.ab y i) ∧ ∀ a : M.B, ∃ v ∈ M.V, M.ab v = a := by
  obtain ⟨-, -, act, c, up, U, hP, -⟩ := M.ex
  exact ⟨hP.2.2.1, hP.2.2.2.1⟩
variable (M' : ModAtEveryPrime X) (V : Subgroup X.F) (hsym : ∀ v ∈ V, ∃ y : SymAtEveryPrime M' M', y.Conj v)

def conjLatticeMapAtEveryPrime (v : V) : M'.B →ₗ[ℤ_[p]] M'.B := (Classical.choose (hsym v v.2)).q.toLinearMap
variable {M' V hsym}

theorem conjLatticeMap_ab₂_atEveryPrime (v : V) (w : X.F) (hw : w ∈ M'.V) :
    conjLatticeMapAtEveryPrime M' V hsym v (M'.ab w) = M'.ab ((v : X.F) * w * (v : X.F)⁻¹) := by
  have hy := Classical.choose_spec (hsym v v.2)
  show (Classical.choose (hsym v v.2)).q (M'.ab w) = _
  rw [← (Classical.choose (hsym v v.2)).hq w hw, hy.2 w hw]

theorem sym_q_eq_conjLatticeMap₂_atEveryPrime (v : V) (y : SymAtEveryPrime M' M') (hy : y.Conj v) (a : M'.B) : y.q a = conjLatticeMapAtEveryPrime M' V hsym v a := by
  obtain ⟨w, hw, rfl⟩ := (isHom_ab_and_ab_surjective_atEveryPrime M').2 a
  rw [conjLatticeMap_ab₂_atEveryPrime v w hw, ← y.hq w hw, hy.2 w hw]
variable (hnorm : ∀ v ∈ V, ∀ w, w ∈ M'.V ↔ v * w * v⁻¹ ∈ M'.V)
include hnorm

theorem conjLatticeMap_mul₂_atEveryPrime (v1 v2 : V) : conjLatticeMapAtEveryPrime M' V hsym (v1 * v2) = (conjLatticeMapAtEveryPrime M' V hsym v1).comp (conjLatticeMapAtEveryPrime M' V hsym v2) := by
  apply LinearMap.ext
  intro a
  obtain ⟨w, hw, rfl⟩ := (isHom_ab_and_ab_surjective_atEveryPrime M').2 a
  have hw2 : (v2 : X.F) * w * (v2 : X.F)⁻¹ ∈ M'.V := (hnorm v2 v2.2 w).mp hw
  rw [LinearMap.comp_apply, conjLatticeMap_ab₂_atEveryPrime _ w hw, conjLatticeMap_ab₂_atEveryPrime v2 w hw, conjLatticeMap_ab₂_atEveryPrime v1 _ hw2]
  congr 1
  simp only [Subgroup.coe_mul, mul_inv_rev, mul_assoc]

theorem conjLatticeMap_eq_id_of_mem₂_atEveryPrime (v : V) (hv : (v : X.F) ∈ M'.V) : conjLatticeMapAtEveryPrime M' V hsym v = LinearMap.id := by
  apply LinearMap.ext
  intro a
  obtain ⟨w, hw, rfl⟩ := (isHom_ab_and_ab_surjective_atEveryPrime M').2 a
  rw [conjLatticeMap_ab₂_atEveryPrime v w hw, isHom_apply_conj₂ (isHom_ab_and_ab_surjective_atEveryPrime M').1 hv hw, LinearMap.id_apply]

omit hnorm in
theorem conjLatticeMap_one₂_atEveryPrime : conjLatticeMapAtEveryPrime M' V hsym 1 = LinearMap.id := by
  apply LinearMap.ext
  intro a
  obtain ⟨w, hw, rfl⟩ := (isHom_ab_and_ab_surjective_atEveryPrime M').2 a
  rw [conjLatticeMap_ab₂_atEveryPrime 1 w hw]
  simp
variable (hsym)

def conjFormActionAtEveryPrime : V →* Module.End ℂ_[p] (Fin M'.h → ℂ_[p]) where
  toFun v := formPullbackLin (conjLatticeMapAtEveryPrime M' V hsym v⁻¹)
  map_one' := by
    apply LinearMap.ext; intro c
    show formPullback (conjLatticeMapAtEveryPrime M' V hsym 1⁻¹) c = c
    rw [inv_one, conjLatticeMap_one₂_atEveryPrime, formPullback_id₂]
  map_mul' v1 v2 := by
    apply LinearMap.ext; intro c
    show formPullback (conjLatticeMapAtEveryPrime M' V hsym (v1 * v2)⁻¹) c =
      formPullback (conjLatticeMapAtEveryPrime M' V hsym v1⁻¹) (formPullback (conjLatticeMapAtEveryPrime M' V hsym v2⁻¹) c)
    rw [formPullback_comp₂, mul_inv_rev, conjLatticeMap_mul₂_atEveryPrime hnorm]

theorem conjFormAction_apply_atEveryPrime (v : V) (c : Fin M'.h → ℂ_[p]) :
    conjFormActionAtEveryPrime hsym hnorm v c = formPullback (conjLatticeMapAtEveryPrime M' V hsym v⁻¹) c := rfl
variable [hN : (M'.V.subgroupOf V).Normal]

def conjQuotientFormActionAtEveryPrime : V ⧸ M'.V.subgroupOf V →* Module.End ℂ_[p] (Fin M'.h → ℂ_[p]) :=
  QuotientGroup.lift (M'.V.subgroupOf V) (conjFormActionAtEveryPrime hsym hnorm) fun x hx => by
    apply LinearMap.ext; intro c
    rw [conjFormAction_apply_atEveryPrime, Module.End.one_apply]
    have hx' : ((x⁻¹ : V) : X.F) ∈ M'.V := by
      rw [Subgroup.mem_subgroupOf] at hx
      simpa using M'.V.inv_mem hx
    rw [conjLatticeMap_eq_id_of_mem₂_atEveryPrime hnorm _ hx', formPullback_id₂]

theorem conjQuotientFormAction_mk_atEveryPrime (v : V) (c : Fin M'.h → ℂ_[p]) :
    conjQuotientFormActionAtEveryPrime hsym hnorm (QuotientGroup.mk v) c = formPullback (conjLatticeMapAtEveryPrime M' V hsym v⁻¹) c := rfl

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.W72.Sex

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.W72.Sex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X.toBaseAtEveryPrime) (M' : ModAtEveryPrime X) (U1 : Subgroup (padicAbsGaloisGroup p))

def isAlgebraicFormOnOpenAtEveryPrime (c : Fin M'.h → ℂ_[p]) : Prop :=
  ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ U ≤ U1 ∧ ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U →
    ∀ v ∈ M'.V, form c (M'.ab (A.ρ1 u v)) = chi p u * (u : padicAbsGaloisGroup p) • form c (M'.ab v)
variable {A M' U1}

theorem isAlgebraicFormOnOpen_zero₃_atEveryPrime (hU1 : IsOpen (U1 : Set (padicAbsGaloisGroup p))) : isAlgebraicFormOnOpenAtEveryPrime A M' U1 0 :=
  ⟨U1, hU1, le_rfl, fun u _ v _ => by simp only [form_zero_left₂, padicAbsGalois_smul_def, map_zero, mul_zero]⟩

theorem isAlgebraicFormOnOpen_add₃_atEveryPrime (c c' : Fin M'.h → ℂ_[p]) (hc : isAlgebraicFormOnOpenAtEveryPrime A M' U1 c) (hc' : isAlgebraicFormOnOpenAtEveryPrime A M' U1 c') :
    isAlgebraicFormOnOpenAtEveryPrime A M' U1 (c + c') := by
  obtain ⟨U, hU, hUl, hUe⟩ := hc
  obtain ⟨U', hU', hUl', hUe'⟩ := hc'
  refine ⟨U ⊓ U', hU.inter hU', inf_le_left.trans hUl, fun u hu v hv => ?_⟩
  rw [form_add_left₂, form_add_left₂, hUe u (Subgroup.mem_inf.mp hu).1 v hv, hUe' u (Subgroup.mem_inf.mp hu).2 v hv]
  simp only [padicAbsGalois_smul_def, map_add, mul_add]

theorem isAlgebraicFormOnOpen_rat_smul₃_atEveryPrime (q : ℚ) (c : Fin M'.h → ℂ_[p]) (hc : isAlgebraicFormOnOpenAtEveryPrime A M' U1 c) :
    isAlgebraicFormOnOpenAtEveryPrime A M' U1 ((q : ℂ_[p]) • c) := by
  obtain ⟨U, hU, hUl, hUe⟩ := hc
  refine ⟨U, hU, hUl, fun u hu v hv => ?_⟩
  rw [form_smul_left₂, form_smul_left₂, hUe u hu v hv]
  simp only [padicAbsGalois_smul_def, map_mul, map_ratCast]
  ring

variable (M') in
theorem isHom_form_ab₂_atEveryPrime (c : Fin M'.h → ℂ_[p]) : isContinuousHomToCp p M'.V fun v : M'.V => form c (M'.ab v) := by
  obtain ⟨hom, -⟩ := isHom_ab_and_ab_surjective_atEveryPrime M'
  refine ⟨?_, fun u v => ?_⟩
  · unfold form
    refine continuous_finsetSum _ fun i _ => ?_
    refine Continuous.mul ?_ continuous_const
    have h1 : Continuous fun v : M'.V => M'.ab v i :=
      (continuousOn_iff_continuous_restrict.mp (hom i).1)
    exact ((AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont).comp h1
  · show form c (M'.ab ((u : X.F) * v)) = _
    rw [isHom_apply_mul hom u.2 v.2, latticeForm_add_right]

theorem weight_one_of_isAlgebraicFormOnOpen₂_atEveryPrime (c : Fin M'.h → ℂ_[p]) (hc : isAlgebraicFormOnOpenAtEveryPrime A M' U1 c) : M'.ClosedFormHasWeight 1 c := by
  obtain ⟨U, hU, -, hUe⟩ := hc
  refine ⟨(U ⊓ A.G1).comap (padicInertiaSubgroup p).subtype, ?_, ?_, isHom_form_ab₂_atEveryPrime M' c, ?_⟩
  · exact (hU.inter A.G1_open).preimage continuous_subtype_val
  · intro τ hτ
    exact (A.mem τ).mpr (Subgroup.mem_inf.mp hτ).2
  · intro σ hσ u hu
    have hG : (((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ∈ A.G1 := (A.mem _).mp σ.2
    let s : A.G1 := ⟨_, hG⟩
    have hres : A.ρ1 s = X.ρ σ := A.res σ s rfl
    have hs : (s : padicAbsGaloisGroup p) ∈ U := (Subgroup.mem_inf.mp hσ).1
    have e := hUe s hs u u.2
    rw [hres] at e
    show form c (M'.ab (X.ρ σ u)) = _
    rw [e, zpow_one]
    rfl

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.W72.Sex

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.W72.Sex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} {M' : ModAtEveryPrime X} {U1 : Subgroup (padicAbsGaloisGroup p)}

theorem mem_of_rho1_apply_mem_atEveryPrime (hU1m : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U1 → ∀ v ∈ M'.V, A.ρ1 u v ∈ M'.V)
    (s : A.G1) (hs : (s : padicAbsGaloisGroup p) ∈ U1) (y : X.F) (hy : A.ρ1 s y ∈ M'.V) : y ∈ M'.V := by
  have hs' : ((s⁻¹ : A.G1) : padicAbsGaloisGroup p) ∈ U1 := by simpa using U1.inv_mem hs
  have := hU1m s⁻¹ hs' _ hy
  rwa [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply] at this

theorem exists_open_inv_mul_rho1_mem_atEveryPrime (hU1 : IsOpen (U1 : Set (padicAbsGaloisGroup p)))
    (hU1m : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U1 → ∀ v ∈ M'.V, A.ρ1 u v ∈ M'.V) (w : X.F) :
    ∃ Uw : Subgroup (padicAbsGaloisGroup p), IsOpen (Uw : Set (padicAbsGaloisGroup p)) ∧ Uw ≤ U1 ∧
      ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ Uw → w⁻¹ * A.ρ1 u w ∈ M'.V := by
  let Uw : Subgroup (padicAbsGaloisGroup p) :=
    { carrier := {g | g ∈ U1 ∧ ∃ hg : g ∈ A.G1, w⁻¹ * A.ρ1 ⟨g, hg⟩ w ∈ M'.V}
      one_mem' := ⟨U1.one_mem, A.G1.one_mem, by
        have : (⟨1, A.G1.one_mem⟩ : A.G1) = 1 := rfl
        rw [this, map_one, MulAut.one_apply, inv_mul_cancel]; exact M'.V.one_mem⟩
      mul_mem' := by
        rintro a b ⟨ha, ha1, ha2⟩ ⟨hb, hb1, hb2⟩
        refine ⟨U1.mul_mem ha hb, A.G1.mul_mem ha1 hb1, ?_⟩
        have : (⟨a * b, A.G1.mul_mem ha1 hb1⟩ : A.G1) = ⟨a, ha1⟩ * ⟨b, hb1⟩ := rfl
        rw [this, map_mul, MulAut.mul_apply]
        have e : A.ρ1 ⟨b, hb1⟩ w = w * (w⁻¹ * A.ρ1 ⟨b, hb1⟩ w) := by group
        rw [e, map_mul]
        have := M'.V.mul_mem ha2 (hU1m ⟨a, ha1⟩ ha _ hb2)
        simpa [mul_assoc] using this
      inv_mem' := by
        rintro a ⟨ha, ha1, ha2⟩
        refine ⟨U1.inv_mem ha, A.G1.inv_mem ha1, ?_⟩
        have hinv : (⟨a⁻¹, A.G1.inv_mem ha1⟩ : A.G1) = (⟨a, ha1⟩ : A.G1)⁻¹ := rfl
        rw [hinv]
        refine mem_of_rho1_apply_mem_atEveryPrime hU1m ⟨a, ha1⟩ ha _ ?_
        rw [map_mul, map_inv, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
        have e : A.ρ1 ⟨a, ha1⟩ w = w * (w⁻¹ * A.ρ1 ⟨a, ha1⟩ w) := by group
        rw [e, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
        exact M'.V.inv_mem ha2 }
  refine ⟨Uw, ?_, fun g hg => hg.1, fun u hu => ?_⟩
  · apply Subgroup.isOpen_of_mem_nhds Uw (g := 1)
    let S : Set A.G1 := {s | w⁻¹ * A.ρ1 s w ∈ M'.V}
    have hc : Continuous fun s : A.G1 => w⁻¹ * A.ρ1 s w :=
      continuous_const.mul (A.cont.comp (continuous_id.prodMk continuous_const))
    have hS : IsOpen S := (M'.ex.1).preimage hc
    have hO : IsOpen ((Subtype.val : A.G1 → padicAbsGaloisGroup p) '' S) := A.G1_open.isOpenMap_subtype_val S hS
    refine Filter.mem_of_superset ((hU1.inter hO).mem_nhds ⟨U1.one_mem, ⟨1, by
      show w⁻¹ * A.ρ1 1 w ∈ M'.V
      rw [map_one, MulAut.one_apply, inv_mul_cancel]; exact M'.V.one_mem, rfl⟩⟩) ?_
    rintro g ⟨hg1, ⟨s, hs, rfl⟩⟩
    exact ⟨hg1, s.2, hs⟩
  · obtain ⟨-, hu1, hu2⟩ := hu
    exact hu2
variable {V : Subgroup X.F} {hsym : ∀ v ∈ V, ∃ y : SymAtEveryPrime M' M', y.Conj v}

theorem isAlgebraicFormOnOpen_pullback_conj_atEveryPrime (hU1 : IsOpen (U1 : Set (padicAbsGaloisGroup p)))
    (hU1m : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U1 → ∀ v ∈ M'.V, A.ρ1 u v ∈ M'.V)
    (hnorm : ∀ v ∈ V, ∀ w, w ∈ M'.V ↔ v * w * v⁻¹ ∈ M'.V) (w : V) (c : Fin M'.h → ℂ_[p])
    (hc : isAlgebraicFormOnOpenAtEveryPrime A M' U1 c) : isAlgebraicFormOnOpenAtEveryPrime A M' U1 (formPullback (conjLatticeMapAtEveryPrime M' V hsym w) c) := by
  obtain ⟨U, hU, hUl, hUe⟩ := hc
  obtain ⟨Uw, hUw, hUwl, hUwe⟩ := exists_open_inv_mul_rho1_mem_atEveryPrime hU1 hU1m (w : X.F)
  refine ⟨U ⊓ Uw, hU.inter hUw, inf_le_left.trans hUl, fun u hu v hv => ?_⟩
  have hu1 := (Subgroup.mem_inf.mp hu).1
  have hu2 := (Subgroup.mem_inf.mp hu).2
  have hv' : A.ρ1 u v ∈ M'.V := hU1m u (hUl hu1) v hv
  have hwv : (w : X.F) * v * (w : X.F)⁻¹ ∈ M'.V := (hnorm w w.2 v).mp hv
  rw [formPullback_form, formPullback_form, conjLatticeMap_ab₂_atEveryPrime w _ hv', conjLatticeMap_ab₂_atEveryPrime w v hv, ← hUe u hu1 _ hwv]
  congr 1
  have ht := hUwe u hu2
  set t := (w : X.F)⁻¹ * A.ρ1 u w with ht_def
  have e1 : A.ρ1 u ((w : X.F) * v * (w : X.F)⁻¹) = (w : X.F) * (t * A.ρ1 u v * t⁻¹) * (w : X.F)⁻¹ := by
    rw [map_mul, map_mul, map_inv, ht_def]
    group
  have htx : t * A.ρ1 u v * t⁻¹ ∈ M'.V := M'.V.mul_mem (M'.V.mul_mem ht hv') (M'.V.inv_mem ht)
  rw [e1, ← conjLatticeMap_ab₂_atEveryPrime (hsym := hsym) w _ hv', ← conjLatticeMap_ab₂_atEveryPrime (hsym := hsym) w _ htx, isHom_apply_conj₂ (isHom_ab_and_ab_surjective_atEveryPrime M').1 ht hv']

theorem isAlgebraicFormOnOpen_actionClosed_atEveryPrime (hU1 : IsOpen (U1 : Set (padicAbsGaloisGroup p)))
    (hU1m : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U1 → ∀ v ∈ M'.V, A.ρ1 u v ∈ M'.V)
    (hnorm : ∀ v ∈ V, ∀ w, w ∈ M'.V ↔ v * w * v⁻¹ ∈ M'.V) [(M'.V.subgroupOf V).Normal] :
    actionClosedPredicate (conjQuotientFormActionAtEveryPrime hsym hnorm) (isAlgebraicFormOnOpenAtEveryPrime A M' U1) where
  zero := isAlgebraicFormOnOpen_zero₃_atEveryPrime hU1
  add := isAlgebraicFormOnOpen_add₃_atEveryPrime
  rat := isAlgebraicFormOnOpen_rat_smul₃_atEveryPrime
  act g x hx := by
    induction g using QuotientGroup.induction_on with
    | H v =>
      rw [conjQuotientFormAction_mk_atEveryPrime]
      exact isAlgebraicFormOnOpen_pullback_conj_atEveryPrime hU1 hU1m hnorm v⁻¹ x hx

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.W72.Sex

end
