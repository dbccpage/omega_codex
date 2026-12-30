import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.TensorProduct
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.SymmetricPowers
import Gln.Functoriality.SmallRank.Statements.Functoriality.ArtinAutomorphy
section
open NumberField Matrix Filter IsDedekindDomain
open scoped Pointwise Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality.CentralCharacterParameters
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicComparison (Rp GLv)
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc WeilDeligneTheory
theorem bas (S : SupercuspidalCorrespondenceExists) : Bas := ⟨LocalCoefficients.inv, LocalCoefficients.cusps, LocalCoefficients.habs, LocalCoefficients.conj, LocalCoefficients.gl1, LocalCoefficients.cc, LocalCoefficients.locF_holds, LocalCoefficients.locInf, LocalCoefficients.complexConjLocalComponents_holds,
  LocalCoefficients.locConj, recX LocalCoefficients.wlf (LocalCoefficients.Det.locP S)⟩
theorem one_par' (S : SupercuspidalCorrespondenceExists) (x : Pt) : (Hecke.one x.k).cusp.par x = {((locOf x).one, 0)} := by
  have L : (Hecke.one x.k).cusp.IsLoc x.v (twC (AutomorphicRepresentationsGL.triv _) ((1 : x.Kˣ →* ℂˣ).comp GeneralLinearGroup.det)) := by
    refine ⟨⟨fun y => by simp only [AutomorphicRepresentationsGL.triv, MonoidHom.one_comp, twC, MonoidHom.one_apply, Units.val_one, one_smul, MonoidHom.coe_mk,
    OneHom.coe_mk, Module.End.one_apply, Set.ofPred_true, isOpen_univ], (inferInstance : Nontrivial ℂ), fun V _ => ?_⟩,
      LinearMap.toSpanSingleton ℂ _ 1, fun e => ?_, fun y => ?_, fun g y => ?_⟩
    · exact (isSimpleModule_iff_finrank_eq_one.2 (Module.finrank_self ℂ)).eq_bot_or_eq_top V
    · have : (1 : ℂ) • (1 : ℂ) = 0 := congrFun (DFunLike.congr_fun e (1 : ℂ)) 1
      simp at this
    · exact Submodule.mem_span_singleton.2 ⟨y, rfl⟩
    · funext h; simp only [AutomorphicRepresentationsGL.triv, MonoidHom.one_comp, twC, MonoidHom.one_apply, Units.val_one, one_smul, MonoidHom.coe_mk,
        OneHom.coe_mk, Module.End.one_apply, LinearMap.toSpanSingleton_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
        mul_one, SymplecticTransfer.rt]
  rw [LocalCoefficients.Det.par_eq S L, ((LocalCoefficients.recs S).1 x).gl1 1 continuous_const]
  refine GaloisRepresentationBasics.Z_ext fun t g hg => ?_
  rw [Z_one x t hg, Z_parQ LocalCoefficients.wlf x continuous_const t ⟨g, hg⟩]; rfl
theorem char_par' (S : SupercuspidalCorrespondenceExists) (x : Pt) (χ : Hecke x.k) : χ.cusp.par x = parameterOfQuasicharacter x (χ.loc x.v) := by
  rw [← χ.one_tw, (LocalCoefficients.Det.parOps S 1 x _).2.1, one_par' S]
  exact GaloisRepresentationBasics.Z_ext fun t g hg => by rw [z_tenP weil, Z_one x t hg, one_mul]
theorem cc_det' (S : SupercuspidalCorrespondenceExists) (x : Pt) (π : Cusp x.k (Fin 2)) {ω} (h : π.IsCC ω) :
    TotallyRealAndCMFunctoriality.IsDet x (π.par x) (ω.cusp.par x) := fun σ s e t w => by
  have L := LocalCoefficients.locF_holds _ 2 π x.v
  rw [char_par' S x ω, Z_parQ LocalCoefficients.wlf x ((LocalCoefficients.habs _).2 ω |>.2 x.v).1]
  exact (((LocalCoefficients.recs S).1 x).cc _ _ _ _ σ L.1.1 (L.2.2.2.2.2.1 ω h) s e w).symm
end TotallyRealFunctoriality.CentralCharacterParameters
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction.Loc
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open SymmetricPowerRankTwo CentralCharacterParameters
section
variable {F : Fld} [NumberField F]
theorem ae_pair (I : In) {f : Cusp F (Fin 2)} (u : f.Unitary) : ∀ᶠ v in cofinite, (f.loc v).Sph ∧ ∃ a b t, sat (f.loc v) = {a, b} ∧
    lch (CMBaseChange.om (cf f two_pos)) v = nu _ t ∧ ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-t) = a * b ∧ a ≠ 0 ∧ b ≠ 0 ∧
    ((CMBaseChange.om (cf f two_pos)).cusp.loc v).Sph ∧ sat ((CMBaseChange.om (cf f two_pos)).cusp.loc v) = {a * b} := by
  filter_upwards [sph_ev I ({cf f two_pos} : Isob F)] with v s
  have s0 : (f.loc v).Sph := isobaric_spherical_singleton_iff.1 s
  obtain ⟨a, b, hab⟩ := CMBaseChange.sat_pair I (P := cf f two_pos) rfl s0
  obtain ⟨t, h, e⟩ := CMBaseChange.centralCharacter_spherical I (cf f two_pos) s0
  have hab' : sat (f.loc v) = {a, b} := hab
  have e' : ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-t) = a * b := by
    rw [e]
    show (sat (f.loc v)).prod = _
    rw [hab']; simp [Multiset.insert_eq_cons]
  have o := one_sat I.glob (k := F) v
  have w := CMBaseChange.sph_tw I (CMBaseChange.trivialCharacterMember I).1 (CMBaseChange.trivialCharacterMember I).2.1 (CMBaseChange.om (cf f two_pos)) h o.1
  have w1 : (CMBaseChange.trivialCharacterMember I : CMBaseChange.RR F).1.f.tw (CMBaseChange.om (cf f two_pos)) = (CMBaseChange.om (cf f two_pos)).cusp := Hecke.one_tw _
  have w2 : sat ((CMBaseChange.trivialCharacterMember I : CMBaseChange.RR F).1.f.loc v) = {1} := o.2
  rw [w1, w2, e'] at w
  refine ⟨s0, a, b, t, hab', h, e', CMBaseChange.sat_ne I (cf f two_pos) s0 (by rw [show sat ((cf f two_pos).f.loc v) = _ from hab']; simp),
    CMBaseChange.sat_ne I (cf f two_pos) s0 (by rw [show sat ((cf f two_pos).f.loc v) = _ from hab']; simp), w.1, ?_⟩
  rw [w.2]; simp
theorem cuspForm_mk_injective {n : ℕ} {f g : Cusp F (Fin n)} {h : 0 < n} (e : (cf f h : CF F) = cf g h) : f = g := by
  have := congrArg Subtype.val e
  exact eq_of_heq (Sigma.mk.inj this).2
theorem dual_tw (I : In) {f : Cusp F (Fin 2)} (u : f.Unitary) : f.dual.tw (CMBaseChange.om (cf f two_pos)) = f := by
  have ud : f.dual.Unitary := BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricDual (A := {cf f two_pos}) (fun _ m => by rw [Multiset.mem_singleton.1 m]; exact u)
    (cf f.dual two_pos) (by simp [dualI])
  have ut : (f.dual.tw (CMBaseChange.om (cf f two_pos))).Unitary := BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ _ (CMBaseChange.UH_om_of_unitary u) ud
  have := I.smo F {cf (f.dual.tw (CMBaseChange.om (cf f two_pos))) two_pos} {cf f two_pos}
    (fun _ m => by rw [Multiset.mem_singleton.1 m]; exact ut) (fun _ m => by rw [Multiset.mem_singleton.1 m]; exact u) ?_
  · exact cuspForm_mk_injective (Multiset.singleton_inj.1 this)
  filter_upwards [ae_pair I u] with v h
  obtain ⟨s, a, b, t, hab, hl, e, a0, b0, -⟩ := h
  obtain ⟨d1, d2⟩ := AutomorphicTensorProduct.sat_dual I.glob I.exp two_pos u s
  have w := (CMBaseChange.sph_tw I (cf f.dual two_pos) ud (CMBaseChange.om (cf f two_pos)) hl d1).2
  rw [isobaric_satake_singleton, isobaric_satake_singleton]
  refine Eq.trans w ?_
  show Multiset.map _ (sat (f.dual.loc v)) = sat (f.loc v)
  rw [d2, hab, e]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
  rw [inv_mul_cancel_left₀ a0, show b⁻¹ * (a * b) = a by field_simp]
  exact Multiset.cons_swap _ _ _ |>.trans (by simp [Multiset.insert_eq_cons]) 
end
theorem c4 (S : SupercuspidalCorrespondenceExists) (I : In) (h2 : TensorProductLocalParameters.T2) (hd : IsobaricUnitaryDecomposition) (hs : SmallExponentRigidity) (h3 : T3F) (hr : ReX) (hu : CMBaseChange.Uni) (ha : TotallyRealAndCMFunctoriality.RamanujanRankLeFive)
    (hc : C4S) : TotallyRealAndCMFunctoriality.SymmetricPowerFunctorialityGL2 := by
  intro F _ tF π0 h j
  have tr : IsTotallyRealOrCM₂ F := .inl tF
  obtain ⟨⟨n, f⟩, hn, u⟩ := π0
  obtain rfl : n = 2 := h
  let π : UC F := ⟨⟨2, f⟩, hn, u⟩
  let ω : Hecke F := CMBaseChange.om (cf f two_pos)
  have hω : f.IsCC ω := f.exists_cc.choose_spec
  have uω : ω.cusp.Unitary := TotallyRealAndCMFunctoriality.cc_unitary u hω
  let Ω : UC F := ⟨⟨1, ω.cusp⟩, one_pos, uω⟩
  have Tπ := ha F π (by show 2 ≤ 5; omega)
  have TΩ := ha F Ω (by show 1 ≤ 5; omega)
  choose V uV rV sV using fun j => hc F f j tr u
  have AE := ae_pair I u
  have uP : AutomorphicTensorProduct.Unit {ofUnitaryCusp π} := unitary_singleton_unitaryCusp π
  have uW : AutomorphicTensorProduct.Unit {ofUnitaryCusp Ω} := unitary_singleton_unitaryCusp Ω
  have V0 : V 0 = {(CMBaseChange.trivialCharacterMember I).1} := I.smo F _ _ (uV 0) (fun _ m => by rw [Multiset.mem_singleton.1 m]; exact (CMBaseChange.trivialCharacterMember I).2.1) (by
    filter_upwards [AE, sV 0] with v h1 h2
    obtain ⟨-, a, b, t, hab, -⟩ := h1
    rw [h2 a b hab, isobaric_satake_singleton]
    exact (by simp [TensorProductLocalParameters.hsym] : TensorProductLocalParameters.hsym a b 0 = {1}).trans (one_sat I.glob v).2.symm)
  have V1 : V 1 = {ofUnitaryCusp π} := I.smo F _ _ (uV 1) uP (by
    filter_upwards [AE, sV 1] with v h1 h2
    obtain ⟨-, a, b, t, hab, -⟩ := h1
    rw [h2 a b hab, isobaric_satake_singleton]
    refine Eq.trans ?_ hab.symm
    rw [CMBaseChange.symPowWeights_succ_left]; simp [TensorProductLocalParameters.hsym, Multiset.insert_eq_cons])
  have R : ∀ k, (∀ v, tenP (f.par (ptV F v)) (LocalLanglandsCorrespondence.parI (ptV F v) (V (k + 1))) =
      LocalLanglandsCorrespondence.parI (ptV F v) (V (k + 2)) + tenP (LocalLanglandsCorrespondence.parI (ptV F v) (V k)) (ω.cusp.par (ptV F v))) ∧
      ∀ w, TotallyRealAndCMFunctoriality.RealParameterComparison.tn (f.parR w) (realParameterOfSum (V (k + 1)) w) = realParameterOfSum (V (k + 2)) w + TotallyRealAndCMFunctoriality.RealParameterComparison.tn (realParameterOfSum (V k) w) (ω.cusp.parR w) := fun k => by
    obtain ⟨B, -, sp, -⟩ := h2 F {ofUnitaryCusp π} (V (k + 1)) uP (uV _)
    obtain ⟨B', -, sp', -⟩ := h2 F {ofUnitaryCusp Ω} (V k) uW (uV _)
    have w : IsWeakTensorProduct₂ {ofUnitaryCusp π} (V (k + 1)) B := ((PolarisedDeformation.mm2.sph_ae' _).and (PolarisedDeformation.mm2.sph_ae' _)).mono fun v h => (sp v trivial h.1 h.2).2
    have w' : IsWeakTensorProduct₂ {ofUnitaryCusp Ω} (V k) B' := ((PolarisedDeformation.mm2.sph_ae' _).and (PolarisedDeformation.mm2.sph_ae' _)).mono fun v h => (sp' v trivial h.1 h.2).2
    obtain ⟨uB, fB, rB⟩ := c2g S hs h3 hr hu π _ B (uV _) w Tπ
    obtain ⟨uB', fB', rB'⟩ := c2g S hs h3 hr hu Ω _ B' (uV _) w' TΩ
    have e : B = V (k + 2) + B' := I.smo F _ _ uB (fun ρ m => (Multiset.mem_add.1 m).elim (uV _ ρ) (uB' ρ)) (by
      filter_upwards [AE, sV k, sV (k + 1), sV (k + 2), w, w'] with v h1 a1 a2 a3 b1 b2
      obtain ⟨-, a, b, t, hab, -, -, -, -, -, hw⟩ := h1
      rw [b1, show satI (V (k + 2) + B') v = satI (V (k + 2)) v + satI B' v from Multiset.add_bind _ _ _, b2, a1 a b hab, a2 a b hab, a3 a b hab, isobaric_satake_singleton, isobaric_satake_singleton]
      show tens (sat (f.loc v)) _ = _ + tens (sat (ω.cusp.loc v)) _
      rw [hab, hw, CMBaseChange.clebschGordan_tens_hsym]
      simp [tens, mul_comm])
    refine ⟨fun v => ?_, fun w => ?_⟩
    · have a := fB v
      have b := fB' v
      rw [e] at a
      refine a.symm.trans ?_
      exact (Multiset.add_bind _ _ _).trans (congrArg _ (b.trans (tensorParameter_comm _ _ _)))
    · have a := rB w
      have b := rB' w
      rw [e] at a
      refine a.symm.trans ?_
      exact (Multiset.add_bind _ _ _).trans (congrArg _ (b.trans (laws_real.tensorComm₂ _ _)))
  obtain ⟨T, -, un, fin, re, -⟩ := hd S F (V j)
  refine ⟨T, un (uV j), fun v => ?_, fun w => ?_⟩
  · rw [fin v]
    refine TotallyRealAndCMFunctoriality.isSymPowerFinitePlace_of_recurrence (ptV F v) _ _ (fun k => LocalLanglandsCorrespondence.parI (ptV F v) (V k)) ((LocalCoefficients.Det.parOps S _ (ptV F v) f).2.2.2.2.1)
      (cc_det' S (ptV F v) f hω) ?_ ?_ (fun k => (R k).1 v) j
    · show LocalLanglandsCorrespondence.parI (ptV F v) (V 0) = _
      rw [V0]
      exact (Multiset.singleton_bind _ _).trans (one_par' S (ptV F v))
    · show LocalLanglandsCorrespondence.parI (ptV F v) (V 1) = _
      rw [V1]
      exact localParameter_singleton_unitaryCusp v π
  · rw [re w]
    have B := bas S
    refine TotallyRealAndCMFunctoriality.real_symPower_of_recurrence (f.parR w) (ω.cusp.parR w) (fun k => realParameterOfSum (V k) w) (parR_dim (((B.locInf _ _ f).1 w).1 _ |>.2 rfl))
      (parR_dim (((B.locInf _ _ ω.cusp).1 w).1 _ |>.2 rfl)) ?_ (TotallyRealAndCMFunctoriality.cc_sign B f hω _) ?_ ?_ (fun k => (R k).2 w) j
    · have := tw_parR B f.dual ω w
      rw [dual_tw I u, ((B.locInf _ _ f).1 w).2.1] at this
      exact this.symm
    · show realParameterOfSum (V 0) w = _
      rw [V0]
      exact (Multiset.singleton_bind _ _).trans (one_parR B w)
    · show realParameterOfSum (V 1) w = _
      rw [V1]
      exact realParameterOfSum_singleton_unitaryCusp π w
end TotallyRealFunctoriality
end
end
