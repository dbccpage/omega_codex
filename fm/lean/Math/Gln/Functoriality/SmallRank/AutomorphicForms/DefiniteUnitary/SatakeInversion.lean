import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.InertExponentBound
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SphericalComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.GaloisConjugates
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.SplitPlaceIsometry
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.SeparatingCharacters
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.ClassScalarProduct
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.WhittakerModels
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CyclicTowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.TraceFormula.TwistedClasses.HermitianSigns
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.NonSplitPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.AscentDescent
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
section
open NumberField
open scoped Classical
noncomputable section
namespace UnitaryBaseChange.SatakeMultisetInversion
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis.LinkedSegments (supp dm)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open BaseChangeAndInduction (ch nu pull IsSplitCompletionIso)
open AutomorphicTensorProduct (localComponentClass)
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {N : ℕ}
theorem below_fix {w : AutomorphicTensorProduct.Pl E} (hw : AutomorphyLiftingStatement.conjPlace E w = w) :
    AutomorphicTensorProduct.below (IsCMField.complexConj E).toRingEquiv.toRingHom w = w := by
  refine BaseChangeAndInduction.below_eq.2 ?_
  conv_lhs => rw [← hw]
  ext x
  exact Iff.rfl
theorem inv_of {x : WeilDeligneTheory.Pt} {a : LocalHarmonicAnalysis.LinkedSegments.Cl x} {e : x.K ≃+* x.K} (t : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e) (hd : 0 < dm a)
    (p : mirrorClass a = pull e.toRingHom a) {Z : Multiset ℂ} (z2 : supp a = Z.map fun z => ch (nu x z)) :
    (Z.map Neg.neg).map (fun z => ch (nu x z)) = Z.map fun z => ch (nu x z) := by
  have p2 := congrArg supp p
  rw [BaseChangeAndInduction.support_classDual hd, BaseChangeAndInduction.supp_pull t hd, z2, Multiset.map_map, Multiset.map_map] at p2
  rw [Multiset.map_map]
  refine Eq.trans (Multiset.map_congr rfl fun z _ => ?_) (p2.trans (Multiset.map_congr rfl fun z _ => ?_))
  · simp only [Function.comp_apply]
    rw [BaseChangeAndInduction.classDual_character, AutomorphicTensorProduct.nu_inv]
  · simp only [Function.comp_apply]
    rw [AutomorphicTensorProduct.InducedTypeExistence.pull_character]
    congr 1
    exact MonoidHom.ext fun u => AutomorphicTensorProduct.nu_map_of_isometry t z u
theorem fin_inv {q : ℂ} {Z : Multiset ℂ} (p4 : (Z.map Neg.neg).map (fun z => q ^ (-z)) = Z.map fun z => q ^ (-z)) :
    (Z.map fun z => q ^ (-z)).map (·⁻¹) = Z.map fun z => q ^ (-z) := by
  conv_rhs => rw [← p4]
  rw [Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun z _ => by simp [Complex.cpow_neg]
theorem sat_inv (hG : BaseChangeAndInduction.Glob) (hN : 0 < N) (Pi : Cusp E (Fin N)) (hc : IsConjugateSelfDual₂ Pi) {w : AutomorphicTensorProduct.Pl E}
    (hw : AutomorphyLiftingStatement.conjPlace E w = w) (hs : (Pi.loc w).Sph) :
    (AutomorphicTensorProduct.sat (Pi.loc w)).map (·⁻¹) = AutomorphicTensorProduct.sat (Pi.loc w) := by
  have G := hG E N Pi w hN
  obtain ⟨-, -, -, g4, -, g6, -, -, g9, g10, -⟩ := G
  obtain ⟨-, Z, z1, z2⟩ := g10 hs
  obtain ⟨e, he⟩ : ∃ e, IsSplitCompletionIso (IsCMField.complexConj E).toRingEquiv.toRingHom w w e := by
    have := (g9 (IsCMField.complexConj E).toRingEquiv).1
    rwa [below_fix hw] at this
  have p := (g9 (IsCMField.complexConj E).toRingEquiv).2 w e he
  rw [show Pi.cj (IsCMField.complexConj E).toRingEquiv = Pi.dual from hc, g6] at p
  have p3 := inv_of (BaseChangeAndInduction.splE_aut he) (by rw [g4]; exact hN) p z2
  have p4 : (Z.map Neg.neg).map (fun z => (SymplecticTransfer.qv w : ℂ) ^ (-z)) = Z.map fun z => (SymplecticTransfer.qv w : ℂ) ^ (-z) :=
    BaseChangeAndInduction.CuspFormLocalComponents₂.map_qPow_eq_of_map_charClass_eq (x := WeilDeligneTheory.ptV E w) p3
  rw [z1]
  exact fin_inv p4
end UnitaryBaseChange.SatakeMultisetInversion
end
end
section
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace UnitaryBaseChange.SatakeMultisetInversion
open AutomorphicRepresentationsGL (Cusp Hecke IdeleGroup₃ principalIdele₂)
open AutomorphyLiftingStatement (AdConj conjPlace)
set_option linter.unusedSectionVars false
section
variable {E : Type} [Field E] [NumberField E] {n : ℕ} {π : Cusp E (Fin n)} {ω : Hecke E}
theorem un (u : π.Unitary) (c : π.IsCC ω) (x) : ‖(ω.χ x : ℂ)‖ = 1 := by
  obtain ⟨⟨t, ht⟩, -⟩ := (AutomorphicRepresentationsGL.heckeAbs E).2 ω
  obtain ⟨s, s0, hs⟩ := u
  obtain ⟨φ, p, g, q⟩ := π.exists_ne
  have a := mul_left_injective₀ q ((c φ p _ g).symm.trans (hs φ p 1 g))
  have r0 : t = 0 := by
    have := ht (AutomorphicRepresentationsGL.aI 1)
    have h1 : (s * ((1 : ℝ) : ℂ)).re = 0 := by simp [s0]
    rw [a, Complex.norm_exp, h1, Real.exp_zero, AutomorphicRepresentationsGL.ideleNorm_archimedeanScalar, ← Real.exp_mul] at this
    have := (Real.exp_eq_one_iff _).1 this.symm
    simpa [AutomorphicRepresentationsGL.dK_pos.ne'] using this
  rw [ht, r0, Real.rpow_zero]
theorem co_real (u : π.Unitary) {a} (h : π.Wt a) (c : π.IsCC ω) (w : AutomorphicRepresentationsGL.CP E) (z : ℂˣ) (hz : (z : ℂ).im = 0) :
    ω.co w z = 1 := by
  have two : ‖(ω.co w (Units.mk0 2 two_ne_zero) : ℂ)‖ = 1 := un u c _
  rw [LocalCoefficients.Det.cc_co h c] at two
  simp only [Units.val_mk0, norm_mul, norm_zpow, Complex.norm_ofNat, map_ofNat] at two
  rw [← zpow_add₀ two_ne_zero, zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)] at two
  refine Units.ext ?_
  rw [LocalCoefficients.Det.cc_co h c, Complex.conj_eq_iff_im.2 hz, ← zpow_add₀ z.ne_zero, two]
  simp
end
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {π : Cusp E (Fin n)} {ω : Hecke E}
theorem inf_triv (u : π.Unitary) {a} (h : π.Wt a) (c : π.IsCC ω) (x : Eˣ) (hx : star x.val = x.val) :
    ω.χ (((principalIdele₂ E x).1, 1) : IdeleGroup₃ E) = 1 := by
  let Φ : (AutomorphicRepresentationsGL.CP E → ℂˣ) →* ℂˣ := ω.χ.comp ((MonoidHom.inl _ _).comp (MonoidHom.inr _ _))
  have e : (((principalIdele₂ E x).1, 1) : IdeleGroup₃ E) = ((1, (principalIdele₂ E x).1.2), 1) := Prod.ext (Prod.ext (funext fun w =>
    absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1))) rfl) rfl
  rw [e]
  show Φ (principalIdele₂ E x).1.2 = 1
  rw [← Finset.univ_prod_mulSingle (principalIdele₂ E x).1.2, map_prod]
  exact Finset.prod_eq_one fun w _ => co_real u h c w _ (UnitaryBaseChange.Ct.im0 w.1.embedding hx)
abbrev cc (E : Type) [Field E] [NumberField E] [IsCMField E] : E ≃+* E := (IsCMField.complexConj E).toRingEquiv
theorem cc_symm : (cc E).symm = cc E := RingEquiv.ext fun a => (cc E).injective (by
  rw [RingEquiv.apply_symm_apply]; exact (IsCMField.complexConj_apply_apply _ a).symm)
theorem over_cPl (w : AdelicSymplecticBasics.Pl E) : AutomorphicRepresentationsGL.Over (cc E) w (conjPlace E w) := fun a => by
  have : (IsCMField.ringOfIntegersComplexConj E) (RingOfIntegers.mapRingHom (cc E).toRingHom a) = a :=
    RingOfIntegers.ext (IsCMField.complexConj_apply_apply _ _)
  change a ∈ w.asIdeal ↔ (IsCMField.ringOfIntegersComplexConj E) (RingOfIntegers.mapRingHom (cc E).toRingHom a) ∈ w.asIdeal
  rw [this]
def cjC (E : Type) [Field E] [NumberField E] [IsCMField E] : AdConj E where
  c := AutomorphicRepresentationsGL.finiteAdeleRingEquiv (cc E)
  invol x := by
    have := AutomorphicRepresentationsGL.finiteAdeleTransport_symm_apply (σ := cc E) x
    rwa [cc_symm] at this
  ext a := AutomorphicRepresentationsGL.finiteAdeleTransport_algebraMap a
  val x w := by
    have hp : AutomorphicRepresentationsGL.plE (cc E) (conjPlace E w) = w := (over_cPl w).eq.symm
    have ov : WeilDeligneTheory.F.PlaceLiesOverAlong₂ (cc E).toRingHom (AutomorphicRepresentationsGL.plE (cc E) (conjPlace E w)) (conjPlace E w) :=
      Ideal.ext fun a => (AutomorphicRepresentationsGL.over_placeTransport (cc E) (conjPlace E w) a).symm
    have ex : WeilDeligneTheory.F.Ex (cc E).toRingHom (AutomorphicRepresentationsGL.completionTransportEquiv (cc E) (conjPlace E w)).toRingHom :=
      ⟨AutomorphicRepresentationsGL.continuous_completionTransportEquiv _, fun a => AutomorphicRepresentationsGL.completionTransportEquiv_toV _ a⟩
    refine (WeilDeligneTheory.A.val_eq ex ov (AutomorphicRepresentationsGL.completionTransportEquiv (cc E) (conjPlace E w)).surjective (AutomorphicRepresentationsGL.ev _ x)).trans ?_
    have : ∀ u, u = w → Valued.v (AutomorphicRepresentationsGL.ev u x) = Valued.v (x w) := by rintro _ rfl; rfl
    exact this _ hp
theorem fin_triv (hc : UnitaryBaseChange.IsConjugateSelfDual₂ π) (c : π.IsCC ω) (k : (AutomorphyLiftingStatement.Ad E)ˣ) :
    ω.χ (1, (cjC E).u k) * ω.χ (1, k) = 1 := by
  have h1 : π.dual.IsCC (AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj ω (cc E)) := by
    have := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.isCentralCharacter_conj c (cc E)
    rwa [show π.cj (cc E) = π.dual from hc] at this
  have e : ω.χ (AutomorphicRepresentationsGL.cjI (cc E) ((1, k) : IdeleGroup₃ E)) = (ω.χ (1, k)) ^ (-1 : ℤ) :=
    congrArg (fun η : Hecke E => η.χ (1, k)) (π.dual.cc_unique h1 (AutomorphicRepresentationsGL.cc_dual c))
  have ci : AutomorphicRepresentationsGL.cjI (cc E) ((1, k) : IdeleGroup₃ E) = (1, (cjC E).u k) :=
    Prod.ext (Prod.ext rfl (funext fun w => map_one _)) (Units.ext rfl)
  rw [ci] at e
  rw [e, zpow_neg_one, inv_mul_cancel]
end UnitaryBaseChange.SatakeMultisetInversion
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace UnitaryBaseChange.SatakeMultisetInversion
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
variable {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K} {N : ℕ}
theorem scal_ind (z : Fin N → ℂ) (a : (Fv K v)ˣ) (f) (hf : f ∈ AutomorphicComparison.ParabolicInducedSpace (AutomorphicRepresentationsGL.borel N) (fun _ => AutomorphicRepresentationsGL.triv _) z) :
    SymplecticTransfer.rt (GeneralLinearGroup.scalar _ a) f = (∏ i, (‖a.val‖ : ℂ) ^ z i) • f := funext fun g => by
  have iq : (AutomorphicRepresentationsGL.borel N).HasLeviComponent (fun _ => GeneralLinearGroup.scalar _ a) (GeneralLinearGroup.scalar _ a) := ⟨fun a b l => by
    have : a ≠ b := by rintro rfl; exact lt_irrefl _ l
    simp [GeneralLinearGroup.scalar, this], fun i a b => by
      simp [GeneralLinearGroup.scalar, diagonal_apply, Subtype.ext_iff]⟩
  rw [SymplecticTransfer.rt, ← AutomorphicRepresentationsGL.Ld.sc_comm, (AutomorphicComparison.mem_parabolicInducedSpace.1 hf).2 _ _ _ iq]
  have n0 : (‖a.val‖ : ℂ) ≠ 0 := by simp
  have dt : ∀ i, (‖(GeneralLinearGroup.scalar ((AutomorphicRepresentationsGL.borel N).B i) a).val.det‖ : ℂ) = ‖a.val‖ := fun i => by
    have c := BaseChangeAndInduction.CuspFormLocalComponents₂.card_borel i
    simp [GeneralLinearGroup.scalar, c]
  have r0 : ∏ i, (‖a.val‖ : ℂ) ^ (AutomorphicRepresentationsGL.borel N).rho i = 1 := by
    have h : (‖a.val‖ : ℂ) ^ (∑ i, (Fintype.card ((AutomorphicRepresentationsGL.borel N).B i) : ℂ) * (AutomorphicRepresentationsGL.borel N).rho i) = 1 := by
      rw [AutomorphicRepresentationsGL.ZelevinskyClassification.rho_sum, Complex.cpow_zero]
    rw [AutomorphicRepresentationsGL.ZelevinskyClassification.cpow_sum n0] at h
    simpa only [BaseChangeAndInduction.CuspFormLocalComponents₂.card_borel, Nat.cast_one, one_mul] using h
  simp only [dt, Complex.cpow_add _ _ n0, Finset.prod_mul_distrib, r0, mul_one]
  show (_ : ℂ) • (PiTensorProduct.map fun i => (1 : Module.End ℂ ℂ)) (f g) = _
  rw [PiTensorProduct.map_one]
  rfl
theorem scal_of {ρ : Rp (GLv (Fin N) v)} {α} (h : AutomorphicRepresentationsGL.HeckeM ρ α) (a : (Fv K v)ˣ) (ha : ‖a.val‖ = (SymplecticTransfer.qv v)⁻¹) (y : ρ.Y) :
    ρ.π (GeneralLinearGroup.scalar _ a) y = (∏ i, α i) • y := by
  obtain ⟨-, z, ⟨A, hA, -, T, hT, hT'⟩, hα⟩ := h
  obtain ⟨f, hf, rfl⟩ := hT.ge (Submodule.mem_top (x := y))
  rw [← hT' _ f hf, scal_ind z a f (hA hf), map_smul]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have q0 : (0 : ℝ) < SymplecticTransfer.qv v := by exact_mod_cast SymplecticTransfer.residueCard_pos₃ v
  rw [hα, ha, Complex.ofReal_inv, Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg q0.le]; exact Real.pi_pos.ne), Complex.cpow_neg]
end UnitaryBaseChange.SatakeMultisetInversion
end
end
section
open NumberField IsDedekindDomain WithZero
open scoped Classical
noncomputable section
namespace UnitaryBaseChange.SatakeMultisetInversion
open AutomorphicRepresentationsGL (Cusp Hecke IdeleGroup₃ principalIdele₂ localIdeleEmbedding₂)
open AutomorphyLiftingStatement (conjPlace)
open DefiniteUnitaryGroup (cw)
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {π : Cusp E (Fin n)} {ω : Hecke E}
theorem unif (hU : UnitaryLift.Unr E) {w : AutomorphyLiftingStatement.Pl E} (hw : conjPlace E w = w) :
    ∃ p : DefiniteUnitaryGroup.Ew E w, cw (cjC E) hw p = p ∧ Valued.v p = exp (-1 : ℤ) := by
  let _ := DefiniteUnitaryGroup.placeCompletionStarRing (cjC E) hw
  have hv : ∀ x : DefiniteUnitaryGroup.Ew E w, Valued.v (star x) = Valued.v x := DefiniteUnitaryGroup.valuation_localConj (cjC E) hw
  obtain ⟨b₀, hb₀⟩ := hU w hw
  set b := algebraMap E (DefiniteUnitaryGroup.Ew E w) (b₀ : E)
  have hb : Valued.v b ≤ 1 := by rw [DefiniteUnitaryGroup.v_alg]; exact w.valuation_le_one b₀
  have hb' : Valued.v (star b - b) = 1 := by
    change Valued.v (cw (cjC E) hw _ - _) = 1
    rw [DefiniteUnitaryGroup.cw_algebraMap_eq_algebraMap_star, ← map_sub, DefiniteUnitaryGroup.v_alg, hb₀]
  exact UnitaryBaseChange.LandherrOddDegree.fixed_unif hv (w.valuedAdicCompletion_surjective E) hb hb'
theorem cjC_jI_fixed {w : AutomorphyLiftingStatement.Pl E} (hw : conjPlace E w = w) (p : (AdelicSymplecticBasics.Fv E w)ˣ) (hp : cw (cjC E) hw p.val = p.val) :
    (cjC E).c (localIdeleEmbedding₂ w p).2.val = (localIdeleEmbedding₂ w p).2.val := AutomorphicRepresentationsGL.ext_ev fun u => by
  by_cases h : u = w
  · subst h
    show (cjC E).c _ u = _
    rw [DefiniteUnitaryGroup.c_apply (cjC E) hw]
    show cw (cjC E) hw (AutomorphicRepresentationsGL.ev u (AutomorphicRepresentationsGL.upd u 1 p.val)) = AutomorphicRepresentationsGL.ev u (AutomorphicRepresentationsGL.upd u 1 p.val)
    rw [AutomorphicRepresentationsGL.ev_update_self, hp]
  · have h' : conjPlace E u ≠ w := fun e => h (by rw [← AutomorphyLiftingStatement.cPl_cPl u, e, hw])
    show (cjC E).c _ u = _
    rw [DefiniteUnitaryGroup.c_apply (cjC E) (AutomorphyLiftingStatement.cPl_cPl u)]
    show cw (cjC E) _ (AutomorphicRepresentationsGL.ev _ (AutomorphicRepresentationsGL.upd w 1 p.val)) = AutomorphicRepresentationsGL.ev u (AutomorphicRepresentationsGL.upd w 1 p.val)
    rw [AutomorphicRepresentationsGL.ev_update_ne h', AutomorphicRepresentationsGL.ev_update_ne h, map_one, map_one, map_one]
theorem idele_triv (hU : UnitaryLift.Unr E) (u : π.Unitary) {a} (h : π.Wt a) (hc : UnitaryBaseChange.IsConjugateSelfDual₂ π) (c : π.IsCC ω) {s : (AutomorphyLiftingStatement.Ad E)ˣ}
    (hs : (cjC E).c s.val = s.val) : ω.χ (1, s) = 1 := by
  obtain ⟨m, -, hm, -⟩ := UnitaryBaseChange.Ct.key (C := cjC E) (s := s) (ε := fun _ => 1) hU (fun _ => one_ne_zero) hs
  obtain ⟨P, hP⟩ : ∃ P : Finset (InfinitePlace E), Even (P.card + m) := by
    by_cases e : Even m
    · exact ⟨∅, by simpa using e⟩
    · obtain ⟨W⟩ := (inferInstance : Nonempty (InfinitePlace E))
      exact ⟨{W}, by simpa [Nat.even_add_one, add_comm] using e⟩
  obtain ⟨x, ⟨hx, k, hk⟩, -⟩ := hm P hP
  have dec : principalIdele₂ E x = ((principalIdele₂ E x).1, 1) * ((1, s) * ((1, (cjC E).u k) * (1, k))) := by
    refine Prod.ext (by simp) (Units.ext ?_)
    simp only [Prod.snd_mul, one_mul, Units.val_mul]
    exact hk
  have t := ω.triv x
  rw [dec, map_mul, map_mul, map_mul, inf_triv u h c x hx, one_mul, fin_triv hc c k, mul_one] at t
  exact t
theorem prod_one (hU : UnitaryLift.Unr E) (u : π.Unitary) {a} (h : π.Wt a) (hc : UnitaryBaseChange.IsConjugateSelfDual₂ π) {w : AutomorphyLiftingStatement.Pl E} (hw : conjPlace E w = w)
    {α} (hα : AutomorphicRepresentationsGL.HeckeM (π.loc w) α) : ∏ i, α i = 1 := by
  obtain ⟨ω, c⟩ := π.exists_cc
  obtain ⟨p, p1, p2⟩ := unif hU hw
  have p0 : p ≠ 0 := by
    rintro rfl
    rw [map_zero] at p2
    exact WithZero.exp_ne_zero p2.symm
  let pu : (AdelicSymplecticBasics.Fv E w)ˣ := Units.mk0 p p0
  have t := idele_triv hU u h hc c (cjC_jI_fixed hw pu p1)
  have e1 : ω.χ (localIdeleEmbedding₂ w pu) = 1 := t
  have hn : ‖pu.val‖ = (SymplecticTransfer.qv w)⁻¹ := (SymplecticTransfer.norm_of_val w p2).trans (zpow_neg_one _)
  have cc' := (LocalCoefficients.locF_holds E n π w).2.2.2.2.2.1 ω c pu
  rw [((AutomorphicRepresentationsGL.heckeAbs E).2 ω).2 w |>.2 pu, e1] at cc'
  obtain ⟨y, y0, -⟩ := hα.1
  have := scal_of hα pu hn y
  rw [cc'] at this
  simp only [Units.val_one, one_smul, Module.End.one_apply] at this
  exact (smul_left_injective ℂ y0 (by simpa using this.symm))
end UnitaryBaseChange.SatakeMultisetInversion
end
end
section
open NumberField
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula (LG IsTwoSidedHaarMeasure)
open scoped Classical
noncomputable section
namespace UnitaryBaseChange
namespace SatakeMultisetInversion
theorem ex_perm {n : ℕ} {μ μ' : Fin n → ℂ} (e : Finset.univ.val.map μ = Finset.univ.val.map μ') :
    ∃ π : Equiv.Perm (Fin n), μ' = μ ∘ π := by
  have hc : ∀ c, Fintype.card {a // μ' a = c} = Fintype.card {b // μ b = c} := fun c => by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have := congrArg (Multiset.count c) e
    rw [Multiset.count_map, Multiset.count_map] at this
    have h1 : ∀ ν : Fin n → ℂ, (Finset.univ.val.filter fun a => c = ν a).card =
        (Finset.univ.filter fun a => ν a = c).card := fun ν => by
      rw [← Finset.filter_val, Finset.card_val]; congr 1; ext; simp [eq_comm]
    rw [h1, h1] at this
    exact this.symm
  exact ⟨Equiv.ofFiberEquiv (fun c => Fintype.equivOfCardEq (hc c)),
    funext fun a => (Equiv.ofFiberEquiv_map _ a).symm⟩
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem fix_of {v : UnitaryLift.V E} (hv : ¬ UnitaryLift.Split v) : UnitaryLift.cP (UnitaryLift.chosenPlaceAbove₂ v).1 = (UnitaryLift.chosenPlaceAbove₂ v).1 := by
  obtain ⟨w', hw'⟩ : ∃ w' : UnitaryLift.Ov v, UnitaryLift.cP w'.1 = w'.1 := by simpa [UnitaryLift.Split] using hv
  obtain ⟨u, hu⟩ := v.2
  have h1 := w'.2
  have h2 := (UnitaryLift.chosenPlaceAbove₂ v).2
  simp only [hu, Finset.mem_insert, Finset.mem_singleton] at h1 h2
  have hc : UnitaryLift.cP u = u := by
    rcases h1 with h | h
    · rw [h] at hw'; exact hw'
    · rw [h] at hw'; exact ((AutomorphyLiftingStatement.cPl_cPl u).symm.trans hw').symm
  rcases h2 with h | h <;> rw [h]
  · exact hc
  · show AutomorphyLiftingStatement.conjPlace E (AutomorphyLiftingStatement.conjPlace E u) = _
    rw [AutomorphyLiftingStatement.cPl_cPl]; exact hc.symm
theorem perm_heckeM {F : Type} [Field F] [NumberField F] {w : AdelicSymplecticBasics.Pl F} {N : ℕ} (hN : 0 < N) (hT : SimpleTraceFormula.IwahoriDoubleCosetTrace)
    {ρ : Rp (GLv (Fin N) w)} (g : ρ.Good) {α β : Fin N → ℂ} (h : AutomorphicRepresentationsGL.HeckeM ρ α) (u : SimpleTraceFormula.IsUnlinkedParameter (SymplecticTransfer.qv w) α)
    (e : AutomorphicRepresentationsGL.ms α = AutomorphicRepresentationsGL.ms β) : AutomorphicRepresentationsGL.HeckeM ρ β := by
  let m : MeasurableSpace (GLv (Fin N) w) := borel _
  have : BorelSpace (GLv (Fin N) w) := ⟨rfl⟩
  have : LG (GLv (Fin N) w) := SimpleTraceFormula.locallyCompactGroup_generalLinear
  obtain ⟨μ, uμ⟩ := SimpleTraceFormula.exists_isTwoSidedHaarMeasure_generalLinear (v := w) (n := N)
  obtain ⟨M, -, -, -, h4, h5⟩ := hT F w N μ hN ρ g
  obtain ⟨s, rfl⟩ := ex_perm e
  exact h5 _ (by rw [h4 _ h u]; exact Multiset.mem_map.2 ⟨s, Finset.mem_univ_val _, rfl⟩) fun i j => u _ _
end SatakeMultisetInversion
theorem cen : BaseChangeAndInduction.Glob → GenericUnramifiedUnlinked → SimpleTraceFormula.IwahoriDoubleCosetTrace → InertSatakeParameterShape := fun hG hL hT E _ _ n a Pi v hU hv ⟨u, hc, hw⟩ hs => by
  have fix : AutomorphyLiftingStatement.conjPlace E (UnitaryLift.chosenPlaceAbove₂ v).1 = (UnitaryLift.chosenPlaceAbove₂ v).1 := SatakeMultisetInversion.fix_of hv
  have hN : 0 < 2 * n + 1 := by omega
  obtain ⟨g1, g2, g3, -, -, -, -, -, -, g10, -⟩ := hG E _ Pi (UnitaryLift.chosenPlaceAbove₂ v).1 hN
  obtain ⟨⟨α, hα, hsat⟩, -⟩ := g10 hs
  have h0 : (0 : ℂ) ∉ AutomorphicRepresentationsGL.ms α := fun h => by
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 h
    obtain ⟨-, z, -, hz⟩ := hα
    rw [hz i] at hi
    have q0 : ((SymplecticTransfer.qv (UnitaryLift.chosenPlaceAbove₂ v).1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ _).ne'
    rw [Complex.cpow_def_of_ne_zero q0] at hi
    exact Complex.exp_ne_zero _ hi
  have hi := SatakeMultisetInversion.sat_inv hG hN Pi hc fix hs
  rw [hsat] at hi
  obtain ⟨z, z1, z2⟩ := SatakeMultisetInversion.exists_z (n := n) h0 hi (SatakeMultisetInversion.prod_one hU u hw hc fix hα) (by simp [AutomorphicRepresentationsGL.ms])
  exact ⟨z, z1, SatakeMultisetInversion.perm_heckeM hN hT g1 hα (hL E _ _ _ α hN g1 ⟨_, g3.1, g3.2, g2⟩ hα) z2.symm⟩
end UnitaryBaseChange
end
end
