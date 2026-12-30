import Gln.Functoriality.SmallRank.ClassFieldTheory.CMHeckeCharacters.QuadraticReciprocity
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.CMCharacters
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.StarRingDefs
import Gln.Functoriality.SmallRank.TraceFormula.TwistedClasses.HermitianSigns
open scoped NumberField Classical ComplexConjugate
open NumberField IsDedekindDomain Filter Topology WithZero
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (IdeleGroup₃ FiniteAdeles₄ CP RP ev principalIdele₂ coE localIdeleEmbedding₂ IntegralFiniteAdeleUnits Uf uC)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.UnramifiedReciprocity
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem nv {w : Pl E} {x : Fv E w} (hx : x ≠ 0) : ‖x‖ = SymplecticTransfer.qv w ^ log (Valued.v x) :=
  SymplecticTransfer.norm_of_val w (exp_log ((Valuation.ne_zero_iff _).2 hx)).symm
theorem log_of_norm {w : Pl E} {x : Fv E w} (hx : x ≠ 0) {m : ℤ} (h : ‖x‖ = SymplecticTransfer.qv w ^ m) : log (Valued.v x) = m :=
  zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ w) (SymplecticTransfer.one_lt_residueCard₇ w).ne' ((nv hx).symm.trans h)
theorem norm_one_iff {w : Pl E} {x : Fv E w} (hx : x ≠ 0) : ‖x‖ = 1 ↔ Valued.v x = 1 := by
  constructor
  · intro h
    have := log_of_norm hx (m := 0) (by simpa using h)
    have e : exp (log (Valued.v x)) = Valued.v x := exp_log ((Valuation.ne_zero_iff _).2 hx)
    rw [← e, this, exp_zero]
  · intro h
    rw [nv hx, h, log_one, zpow_zero]
def sI : ℂˣ →* ℂˣ := MonoidHom.mk' (fun z => Units.mk0 ((‖(z : ℂ)‖ : ℂ) / z) (by simp)) fun a b =>
  Units.ext (by simp; field_simp)
theorem val_normDivSelf (z : ℂˣ) : (sI z : ℂ) = ‖(z : ℂ)‖ / z := rfl
theorem norm_normDivSelf (z : ℂˣ) : ‖(sI z : ℂ)‖ = 1 := by simp [val_normDivSelf]
theorem continuous_sI : Continuous sI := Units.isEmbedding_val₀.continuous_iff.2 (by
  show Continuous fun z : ℂˣ => ((‖(z : ℂ)‖ : ℂ) / z)
  exact (Complex.continuous_ofReal.comp (continuous_norm.comp Units.continuous_val)).div Units.continuous_val
    fun z => z.ne_zero)
theorem sI_eq_ite_of_im_eq_zero {z : ℂˣ} (h : (z : ℂ).im = 0) : sI z = if (z : ℂ).re < 0 then -1 else 1 := by
  have e : (z : ℂ) = ((z : ℂ).re : ℂ) := Complex.ext (by simp) (by simp [h])
  have r0 : (z : ℂ).re ≠ 0 := fun c => z.ne_zero (by rw [e, c]; simp)
  refine Units.ext ?_
  rw [val_normDivSelf]
  conv_lhs => rw [e]
  generalize (z : ℂ).re = r at r0
  have r1 : (r : ℂ) ≠ 0 := by exact_mod_cast r0
  split_ifs with c
  · simp [Complex.norm_real, abs_of_neg c, r1]
  · simp [Complex.norm_real, abs_of_nonneg (not_lt.1 c), r1]
variable (E) in
def In : Set (Pl E) := {u | AutomorphyLiftingStatement.conjPlace E u = u}
def prZ (x : (FiniteAdeles₄ E)ˣ) : ℤˣ := ∏ᶠ u ∈ In E, (-1) ^ log (Valued.v (ev u x.val))
theorem ne0 (x : (FiniteAdeles₄ E)ˣ) (u : Pl E) : ev u x.val ≠ 0 := (x.isUnit.map (ev u)).ne_zero
theorem fin_ne (x : (FiniteAdeles₄ E)ˣ) : (In E ∩ Function.mulSupport fun u => ((-1 : ℤˣ) ^ log (Valued.v (ev u x.val)))).Finite :=
  (eventually_cofinite.1 (FiniteAdeleRing.isUnit_iff.1 x.isUnit).2).subset fun u hu c => hu.2 (by
    show (-1 : ℤˣ) ^ log (Valued.v (ev u x.val)) = 1
    rw [show Valued.v (ev u x.val) = 1 from c, log_one, zpow_zero])
variable (E) in
def prH : (FiniteAdeles₄ E)ˣ →* ℤˣ := MonoidHom.mk' prZ fun a b => by
  simp only [prZ]
  rw [← finprod_mem_mul_distrib' (fin_ne a) (fin_ne b)]
  refine finprod_mem_congr rfl fun u _ => ?_
  rw [Units.val_mul, map_mul, map_mul, log_mul ((Valuation.ne_zero_iff _).2 (ne0 a u))
    ((Valuation.ne_zero_iff _).2 (ne0 b u)), zpow_add]
theorem inertSignHom_apply (x : (FiniteAdeles₄ E)ˣ) : prH E x = prZ x := rfl
theorem inertSign_eq_one_of_mem_integralUnits {x : (FiniteAdeles₄ E)ˣ} (h : x ∈ IntegralFiniteAdeleUnits E) : prZ x = 1 :=
  finprod_mem_of_eqOn_one fun u _ => by
    rw [(norm_one_iff (ne0 x u)).1 (AutomorphicRepresentationsGL.mem_integralFiniteAdeleUnits_iff.1 h u), log_one, zpow_zero]; rfl
theorem eval_localIdele_self₄ (w : Pl E) (x : (Fv E w)ˣ) : ev w (localIdeleEmbedding₂ w x).2.val = x := AutomorphicRepresentationsGL.ev_update_self _ _ _
theorem eval_localIdele_of_ne₅ {w u : Pl E} (h : u ≠ w) (x : (Fv E w)ˣ) : ev u (localIdeleEmbedding₂ w x).2.val = 1 :=
  (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (map_one _)
theorem inertSign_localIdele_of_conj_eq {w : Pl E} (h : AutomorphyLiftingStatement.conjPlace E w = w) (x : (Fv E w)ˣ) :
    prZ (localIdeleEmbedding₂ w x).2 = (-1) ^ log (Valued.v (x : Fv E w)) := by
  simp only [prZ]
  rw [finprod_mem_inter_mulSupport_eq' _ (In E) {w} fun u hu => ?_, finprod_mem_singleton, eval_localIdele_self₄]
  have : u = w := by
    by_contra c
    refine hu ?_
    show (-1 : ℤˣ) ^ log (Valued.v (ev u (localIdeleEmbedding₂ w x).2.val)) = 1
    rw [eval_localIdele_of_ne₅ c, map_one, log_one, zpow_zero]
  simp [this, In, h]
theorem inertSign_localIdele_of_conj_ne {w : Pl E} (h : AutomorphyLiftingStatement.conjPlace E w ≠ w) (x : (Fv E w)ˣ) : prZ (localIdeleEmbedding₂ w x).2 = 1 :=
  finprod_mem_of_eqOn_one fun u hu => by
    have : u ≠ w := by
      rintro rfl
      exact h hu
    rw [eval_localIdele_of_ne₅ this, map_one, log_one, zpow_zero]; rfl
variable (E) in
def tiH : IdeleGroup₃ E →* ℂˣ := MonoidHom.mk' (fun x => ∏ i, sI (x.1.2 i)) fun a b => by
  simp [Finset.prod_mul_distrib]
variable (E) in
def thH : IdeleGroup₃ E →* ℂˣ := tiH E * (Units.map (Int.castRingHom ℂ).toMonoidHom).comp ((prH E).comp (MonoidHom.snd _ _))
theorem thetaCharacter_apply (x : IdeleGroup₃ E) : thH E x = (∏ i, sI (x.1.2 i)) * Units.map (Int.castRingHom ℂ).toMonoidHom (prZ x.2) := rfl
theorem cont_of_open {A : Type} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] (χ : A →* ℂˣ) (U : Subgroup A)
    (hU : IsOpen (U : Set A)) (h : ∀ u ∈ U, χ u = 1) : Continuous χ := by
  refine continuous_of_continuousAt_one χ ?_
  refine (continuousAt_const (y := (1 : ℂˣ))).congr ?_
  filter_upwards [hU.mem_nhds (one_mem U)] with x hx
  exact (h x hx).symm
theorem continuous_thetaCharacter : Continuous (thH E) := by
  refine Continuous.mul (continuous_finsetProd _ fun i _ => ?_) ?_
  · exact continuous_sI.comp ((continuous_apply i).comp (continuous_snd.comp continuous_fst))
  · refine cont_of_open _ ((IntegralFiniteAdeleUnits E).comap (MonoidHom.snd _ _)) (AutomorphicRepresentationsGL.isOpen_integralFiniteAdeleUnits.preimage continuous_snd) fun u hu => ?_
    show Units.map _ (prZ u.2) = 1
    rw [inertSign_eq_one_of_mem_integralUnits (show u.2 ∈ IntegralFiniteAdeleUnits E from hu), map_one]
theorem norm_thetaCharacter (x : IdeleGroup₃ E) : ‖(thH E x : ℂ)‖ = 1 := by
  rw [thetaCharacter_apply, Units.val_mul, norm_mul, Units.coe_prod, norm_prod]
  rw [Finset.prod_eq_one fun i _ => norm_normDivSelf _, one_mul]
  obtain e | e := Int.units_eq_one_or (prZ x.2) <;> simp [e]
theorem th_rat (hU : UnitaryLift.Unr E) (q : Eˣ) (h : star (q : E) = q) : thH E (principalIdele₂ E q) = 1 := by
  let T := Finset.univ.filter fun W : InfinitePlace E => (W.embedding (q : E)).re < 0
  have hs : ∀ φ : E →+* ℂ, 0 < (φ q).re * if InfinitePlace.mk φ ∈ T then -1 else 1 := fun φ => by
    have := UnitaryBaseChange.Ct.re0 φ h q.ne_zero
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, UnitaryBaseChange.Ct.re_mk]
    split_ifs with e
    · linarith
    · simpa using lt_of_le_of_ne (not_lt.1 e) this.symm
  have r := recip hU (q : E) q.ne_zero h T hs
  have a1 : ∏ i, sI ((principalIdele₂ E q).1.2 i) = (-1) ^ T.card := by
    have : ∀ i : CP E, sI ((principalIdele₂ E q).1.2 i) = if (i.1.embedding (q : E)).re < 0 then -1 else 1 :=
      fun i => sI_eq_ite_of_im_eq_zero (UnitaryBaseChange.Ct.im0 _ h)
    simp only [this]
    refine (Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun w => IsTotallyComplex.isComplex w) _
      (fun W : InfinitePlace E => if (W.embedding (q : E)).re < 0 then (-1 : ℂˣ) else 1) fun i => rfl).trans ?_
    simp [Finset.prod_ite, T]
  have a2 : prZ (principalIdele₂ E q).2 = ∏ᶠ u ∈ {u : ClassFieldsTheory.Pl E | AutomorphyLiftingStatement.conjPlace E u = u}, sg (q : E) u :=
    finprod_mem_congr rfl fun u _ => by
      rw [sg, ← WeilDeligneTheory.F.val_alg]; rfl
  rw [thetaCharacter_apply, a1, a2]
  have := congrArg (Units.map (Int.castRingHom ℂ).toMonoidHom) r
  simpa using this
end UnitaryTraceFormula.UnramifiedReciprocity
