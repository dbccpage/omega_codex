import Gln.Functoriality.SmallRank.Assembly.MainTheorems.MaassModusPonens
section
namespace LocalLanglandsCorrespondence.LocalLanglandsMain
open AutomorphicTensorProduct.TensorProductFromCohomology
theorem _root_.ModusPonensForm.LL.LocalLanglandsConsequences.inp (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : LocalLanglandsCorrespondence.GlobalFamilyInputs := LocalLanglandsCorrespondence.inp (ModusPonensForm.coreStatement_of_globalHypothesis hG) BaseChangeAndInduction.Main.archimedeanBaseChange_holds (ModusPonensForm.galois_representation_property_of hG)
theorem _root_.ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := LocalLanglandsCorrespondence.end1_holds (ModusPonensForm.LL.LocalLanglandsConsequences.inp hG)
theorem _root_.ModusPonensForm.LL.LocalLanglandsConsequences.tt2 (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : CMBaseChange.ParahoricTensorTransfer := CMBaseChange.parahoricTensorTransfer_holds (ModusPonensForm.lifting_hypotheses_bundle_of hG) (ModusPonensForm.lifting_hypotheses_bundle_of hG).core (ModusPonensForm.lifting_initial_case_of hG) weakProductFinitePlacesNonunitary_statement_holds EN_supportCharsFromGamma isobaric_patching_holds
theorem _root_.ModusPonensForm.LL.LocalLanglandsConsequences.nonvanishingS_of_globalHypothesis (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : UnitaryWhittaker.NonVanS := UnitaryWhittaker.nonVanS_all unitary_lift_holds (ModusPonensForm.tensorProduct_hypotheses_of hG) fieldConstructions_holds₂
theorem _root_.ModusPonensForm.LL.LocalLanglandsConsequences.bt2 (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : CMBaseChange.BaseChangeForTwistsUniform := PolarisedDeformation.baseChangeForTwistsUniform_of_out ((ModusPonensForm.lifting_hypotheses_bundle_of hG).bOut clozel_unitary_holds (ModusPonensForm.LL.LocalLanglandsConsequences.inp hG).h90 isobaric_patching_holds)
theorem _root_.ModusPonensForm.LL.LocalLanglandsConsequences.op (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TotallyRealFunctoriality.Open := ⟨ModusPonensForm.coreStatement_of_globalHypothesis hG, ModusPonensForm.galois_representation_property_of hG, ModusPonensForm.LL.LocalLanglandsConsequences.tt2 hG, ModusPonensForm.LL.LocalLanglandsConsequences.bt2 hG, ModusPonensForm.LL.LocalLanglandsConsequences.nonvanishingS_of_globalHypothesis hG, ArchimedeanWhittakerTheory.mbX, UnitaryWhittaker.A.archB2⟩
theorem _root_.ModusPonensForm.LL.LocalLanglandsConsequences.tensor (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TensorProductLocalParameters.T2 ∧ TotallyRealFunctoriality.SatakeTensorOverCMFields := TotallyRealFunctoriality.tensor (ModusPonensForm.LL.LocalLanglandsConsequences.op hG)
end LocalLanglandsCorrespondence.LocalLanglandsMain
end
section
namespace GT.H
open AutomorphicTensorProduct.TensorProductFromCohomology
theorem _root_.ModusPonensForm.ConditionalTransfers.H.c3_coh (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (T : AsmTop) (B : QuadraticBaseChangeGL2Exists) (c : ArchimedeanWhittakerTheory.SectionCoefficientVector) : C3two :=
  c3_of T B (ModusPonensForm.coreStatement_of_globalHypothesis hG) (CMBaseChange.parahoricTensorTransfer_holds (ModusPonensForm.lifting_hypotheses_bundle_of hG) (ModusPonensForm.lifting_hypotheses_bundle_of hG).core (ModusPonensForm.lifting_initial_case_of hG) weakProductFinitePlacesNonunitary_statement_holds EN_supportCharsFromGamma isobaric_patching_holds)
    (LocalLanglandsCorrespondence.supercuspidalCorrespondence_of_galois (ModusPonensForm.coreStatement_of_globalHypothesis hG) BaseChangeAndInduction.Main.archimedeanBaseChange_holds (ModusPonensForm.galois_representation_property_of hG)) (mbX c)
    (ArchimedeanWhittakerTheory.tempered_at_infinity_of_nonvanishing (ModusPonensForm.coreStatement_of_globalHypothesis hG) (ArchimedeanWhittakerTheory.mb' (ArchimedeanWhittakerTheory.entireWhittakerFamily_of_sectionCoefficientVector c) ArchimedeanWhittakerTheory.gx) (UnitaryWhittaker.nonVanS_all unitary_lift_holds (ModusPonensForm.tensorProduct_hypotheses_of hG) fieldConstructions_holds₂))
end GT.H
end
section
namespace GT.H
theorem _root_.ModusPonensForm.ConditionalTransfers.H.c3twoCoh (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : C3two := ModusPonensForm.ConditionalTransfers.H.c3_coh hG asmTop quadratic_baseChange_gl2_totallyComplex ArchimedeanWhittakerTheory.Coef.coefI
end GT.H
end
section
namespace GT
theorem _root_.ModusPonensForm.ConditionalTransfers.supercuspidalCorrespondence_exists (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := LocalLanglandsCorrespondence.supercuspidalCorrespondence_of_galois (ModusPonensForm.coreStatement_of_globalHypothesis hG) BaseChangeAndInduction.Main.archimedeanBaseChange_holds (ModusPonensForm.galois_representation_property_of hG)
theorem _root_.ModusPonensForm.ConditionalTransfers.smfCoh (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TotallyRealFunctoriality.SmallExponentRigidity := TotallyRealFunctoriality.smf (ModusPonensForm.tensorProduct_hypotheses_of hG)
theorem _root_.ModusPonensForm.ConditionalTransfers.mainCoh (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Main := bridge (ModusPonensForm.ConditionalTransfers.smfCoh hG) (ModusPonensForm.ConditionalTransfers.supercuspidalCorrespondence_exists hG) (ModusPonensForm.ConditionalTransfers.H.c3twoCoh hG)
end GT
end
section
namespace GT
theorem _root_.ModusPonensForm.ConditionalTransfers.allRankTwoTempered_holds (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) {K : Type} [Field K] [NumberField K] (t : NumberField.IsTotallyReal K ∨ NumberField.IsCMField K) : AllRankTwoTempered K :=
  allRankTwoTempered_of_supercuspidalCorrespondence (ModusPonensForm.ConditionalTransfers.smfCoh hG) (ModusPonensForm.ConditionalTransfers.supercuspidalCorrespondence_exists hG) (ModusPonensForm.ConditionalTransfers.H.c3twoCoh hG) t
theorem _root_.ModusPonensForm.ConditionalTransfers.mainMod (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : MainMod := fun K _ _ t =>
  have e := endM decM convM bump smoothingInheritsProperties_holds isoM K
  have h := (ModusPonensForm.ConditionalTransfers.allRankTwoTempered_holds hG) t
  ⟨(e.1 (ramA h)).1, (e.1 (ramA h)).2, e.2.1 (selbergRealAdelic_of_tempered h), e.2.2 (selbergComplexAdelic_of_tempered h)⟩
end GT
end
section
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Matrix
namespace ArtinSatoTate
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
namespace GodementJacquetFromRankinSelberg
theorem _root_.ModusPonensForm.ArtinDedekindSatoTate.ParameterLemmas₂.one_par (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) [Fact CharCusp] (x : Pt) : (Hecke.one x.k).cusp.par x = {((trivialIrreducibleWeilCharacter x.k x.P, 0), 0)} :=
  (LocalCoefficients.Det.par_eq (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG) (one_loc x)).trans ((LocalCoefficients.Det.rec_iso (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG) (ρ' := AutomorphicRepresentationsGL.triv _) (one_loc x).1
    ⟨LinearEquiv.refl ℂ ℂ, fun g y => one_smul ℂ y⟩).trans (Lc.rec_triv LocalCoefficients.wlf (LocalCoefficients.Det.locP (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)) (by simp)))
end GodementJacquetFromRankinSelberg
namespace GodementJacquetFromRankinSelberg
theorem _root_.ModusPonensForm.ArtinDedekindSatoTate.ParameterLemmas₂.tw_one (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) [Fact CharCusp] (x : Pt) (z : ℂ) : ((Hecke.one x.k).cusp.twAbs z).par x = {Lc.un x z} := by
  obtain ⟨a1, -, -, -, a5, -⟩ := LocalCoefficients.locF_holds _ 1 (Hecke.one x.k).cusp x.v
  refine (LocalCoefficients.Det.par_eq (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG) (a5 z)).trans ((Lc.rec_tw LocalCoefficients.wlf (LocalCoefficients.Det.locP (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)) a1.1 z).trans ?_)
  exact congrArg (Lc.twP z) ((ModusPonensForm.ArtinDedekindSatoTate.ParameterLemmas₂.one_par hG) x)
end GodementJacquetFromRankinSelberg
namespace GodementJacquetFromRankinSelberg
theorem _root_.ModusPonensForm.ArtinDedekindSatoTate.ParameterLemmas₂.abs_of (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) [Fact CharCusp] {k : Fld} [NumberField k] (c : Cusp k (Fin 1)) (t : ℝ)
    (e : (Hecke.one k).cusp.twAbs (t * Complex.I) = c.dual) (v : Pl k) (s : ℂ) :
    ParameterLFactorInv (Cusp.par (ptV k v) c) s = 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(s + (-t : ℝ) * Complex.I)) := by
  have h2 : c.dual.par (ptV k v) = {Lc.un (ptV k v) (t * Complex.I)} := by
    rw [← e]; exact (ModusPonensForm.ArtinDedekindSatoTate.ParameterLemmas₂.tw_one hG) (ptV k v) _
  have h3 := (LocalCoefficients.Det.parOps (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG) 1 (ptV k v) c.dual).1
  rw [show c.dual.dual = c from (LocalCoefficients.cusps k 1 c).2.1, h2] at h3
  rw [h3, parameterLFactorInv_dual₂ _ (by simp), show ((ptV k v).q : ℂ) = (Ideal.absNorm v.asIdeal : ℂ) from
    congrArg Nat.cast (LocalCoefficients.wlf.weil.phi (ptV k v)).2.2.2]
  push_cast; ring_nf
end GodementJacquetFromRankinSelberg
theorem _root_.ModusPonensForm.ArtinDedekindSatoTate.intL (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : GodementJacquetLFunction₂ := by
  intro k _ π hA
  have : Fact CharCusp := ⟨LocalCoefficients.gl1.1⟩
  obtain ⟨⟨n, c⟩, hn, hu⟩ := π
  replace hn : 0 < n := hn
  let c' : Cusp k (Fin 1) := (Hecke.one k).cusp
  have u' : c'.Unitary := (UC.one k).2.2
  have gp : ∀ v, GoodPsi (ptV k v) (psi (ptV k v)) := fun v => (WeilDeligneTheory.psi'.std _).2
  have sh := fun v => RankinSelbergTheory.Main.sha k n c v (psi (ptV k v)) hn (gp v).1 (gp v).2
  have sh' := fun v => RankinSelbergTheory.Main.sha k 1 c' v (psi (ptV k v)) one_pos (gp v).1 (gp v).2
  choose P Pd ε h using fun v => LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds (ptV k v) n 1 (c.loc v) (c'.loc v) (psi (ptV k v)) hn one_pos
    (sh v).1 (sh' v).1 (gp v) (sh v).2 (sh' v).2
  have Pe : ∀ v s, (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (Cusp.par (ptV k v) c) s := fun v s => by
    refine (((LocalCoefficients.recs (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)).1 (ptV k v)).pair n 1 (c.loc v) (c'.loc v) (psi (ptV k v)) (P v) (Pd v) (ε v) hn
      one_pos (sh v).1 (sh' v).1 (gp v) (sh v).2 (sh' v).2 (h v) s).1.trans ?_
    have o : rec' (ptV k v) (Fin 1) (c'.loc v) = {((locOf (ptV k v)).one, 0)} := (ModusPonensForm.ArtinDedekindSatoTate.ParameterLemmas₂.one_par hG) (ptV k v)
    rw [o, (LocalCoefficients.wlf.laws (ptV k v)).tensorParameter_one]
    rfl
  have nd : ∀ t, ¬ RankinSelbergTheory.Du c c' t := by
    rintro t ⟨rfl, e⟩
    exact hA ⟨-t, fun v s => (ModusPonensForm.ArtinDedekindSatoTate.ParameterLemmas₂.abs_of hG) c t e v s⟩
  obtain ⟨f, df, -, x₀, hf⟩ := (RankinSelbergTheory.Main.ent k n 1 c c' P Pd ε hn one_pos hu u' h).1 nd
  refine ⟨f, x₀, df, fun s hs => ?_⟩
  obtain ⟨a, ha, e⟩ := hf s hs
  have e' : f s = a := by simpa using e
  rw [e']
  have r : (fun v => ((P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹) =
      fun v => (ParameterLFactorInv ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters ⟨⟨n, c⟩, hn, hu⟩).fin v) s)⁻¹ := funext fun v => by rw [Pe]; rfl
  exact r ▸ ha
end ArtinSatoTate
end
section
namespace ArtinSatoTate
theorem _root_.ModusPonensForm.ArtinDedekindSatoTate.artin (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Artin := artin_of transp (up (indep profiniteHilbertTheory_holds) (infl profiniteHilbertTheory_holds) sanFrob) fun k _ _ =>
  artinQ (ModusPonensForm.main_theorem_of_hypothesis hG).c5 (ModusPonensForm.ArtinDedekindSatoTate.intL hG) (contragredientHypotheses_of_openKer openKer) frobeniusContragredientCompat₂ (nonTriv openKer (indep profiniteHilbertTheory_holds)) openKer roots hol (indep profiniteHilbertTheory_holds) k
theorem _root_.ModusPonensForm.ArtinDedekindSatoTate.dedekind (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Dedekind :=
  dedekind_of (noInv (ModusPonensForm.ArtinDedekindSatoTate.artin hG) form openKer) galoisClosureStatement_holds (dedekindZetaEqInducedL_of_permDet permDet (permAr profiniteHilbertTheory_holds) eulerZ) form eulerZ sanFrob
end ArtinSatoTate
end
section
open NumberField Filter
open scoped Classical
namespace ArtinSatoTate
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL
theorem _root_.ModusPonensForm.ArtinDedekindSatoTate.rankTwoTensorTransfer_holds₂ (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : RankTwoTensorTransfer := by
  intro F _ tF A π h2
  have O : TotallyRealFunctoriality.FunctorialityClauseHypotheses := (ModusPonensForm.LL.LocalLanglandsConsequences.op hG).op4.op3.op2
  obtain ⟨B, -, sp, -⟩ := (ModusPonensForm.LL.LocalLanglandsConsequences.tensor hG).1 F {TotallyRealFunctoriality.ofUnitaryCusp π} {TotallyRealFunctoriality.ofUnitaryCusp A} (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π) (TotallyRealFunctoriality.unitary_singleton_unitaryCusp A)
  have w : AutomorphicTensorProduct.IsWeakTensorProduct₂ {TotallyRealFunctoriality.ofUnitaryCusp π} {TotallyRealFunctoriality.ofUnitaryCusp A} B :=
    ((PolarisedDeformation.mm2.sph_ae' _).and (PolarisedDeformation.mm2.sph_ae' _)).mono fun v h => (sp v trivial h.1 h.2).2
  obtain ⟨uB, -, rB⟩ := TotallyRealFunctoriality.c2g O.sch O.smF O.t3F O.reX (CMBaseChange.uni O.core.gl) π _ B (TotallyRealFunctoriality.unitary_singleton_unitaryCusp A) w
    ((ModusPonensForm.main_theorem_of_hypothesis hG).c3a F π (by omega))
  obtain ⟨S, rfl⟩ := RankTwoTensorProduct.lift B uB
  refine ⟨S, w.mono fun v e => ?_, fun u => ?_⟩
  · rw [RankTwoTensorProduct.isobaricSatake_eq_map_ofUnitaryCusp, e, RankTwoTensorProduct.satI_singleton_ofUnitaryCusp, RankTwoTensorProduct.satI_singleton_ofUnitaryCusp, AutomorphicTensorProduct.b7_tens_comm]
  · rw [RankTwoTensorProduct.bind_realParameter_eq_realParameterOfSum, rB, TotallyRealFunctoriality.realParameterOfSum_singleton_unitaryCusp]; exact laws_real.tensorComm₂ _ _
end ArtinSatoTate
end
section
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology MeasureTheory UpperHalfPlane
namespace ArtinSatoTate
theorem _root_.ModusPonensForm.ArtinDedekindSatoTate.mBi (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : MBi := by
  intro S0 ρ φ lam hb h0 hn w
  obtain ⟨x, h1, h2⟩ := MaassForm.exists_hilbertCompletionVector_weightZero (LocalHarmonicAnalysis.symplectic_finite_volume _ _) hb h0 hn
  obtain ⟨e, e', t, t', y, y', hp, s1, s2, hl⟩ := InfinitePlaceParameters.par AutomorphicRepresentationsGL.heckeAbs ρ x h1 h2 w
  have T := (ModusPonensForm.main_theorem_of_hypothesis hG).c3a MaassForm.RatAsTotallyRealField.K
    ⟨⟨2, AutomorphicRepresentationsGL.CM.C0 AutomorphicRepresentationsGL.CM.o2 AutomorphicRepresentationsGL.heckeAbs ρ⟩, by norm_num, ⟨0, rfl, AutomorphicRepresentationsGL.CM.cen_ext _ _ _⟩⟩ (by norm_num)
  have hy : y = 0 := T.2.1 w (.inl (e, t), y) (by
    show _ ∈ (AutomorphicRepresentationsGL.CM.C0 AutomorphicRepresentationsGL.CM.o2 AutomorphicRepresentationsGL.heckeAbs ρ).parR w
    rw [hp]; simp)
  obtain rfl : t' = -t := by linarith
  obtain rfl : y' = 0 := by linarith
  subst hy
  refine ⟨e, e', t, hp, ?_⟩
  rw [hl]
  push_cast
  ring_nf
  simp
end ArtinSatoTate
end
section
open NumberField Filter
open scoped Classical
namespace ArtinSatoTate
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL
namespace TemperedComponents
theorem _root_.ModusPonensForm.ArtinDedekindSatoTate.ConditionalTemperedness.temp (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (π : UC MaassForm.RatAsTotallyRealField.K) (h : π.1.1 ≤ 5) : ∀ᶠ v in cofinite, ∀ a ∈ sa π v, ‖a‖ = 1 := by
  have : IsTotallyReal MaassForm.RatAsTotallyRealField.K := inferInstance
  have S' := TotallyRealFunctoriality.smf (ModusPonensForm.tensorProduct_hypotheses_of hG) (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)
  have T := (ModusPonensForm.main_theorem_of_hypothesis hG).c3a MaassForm.RatAsTotallyRealField.K π h
  refine (PolarisedDeformation.mm2.sph_ae' {TotallyRealFunctoriality.ofUnitaryCusp π}).mono fun v hv a ha => ?_
  have := (S'.2 MaassForm.RatAsTotallyRealField.K (TotallyRealFunctoriality.ofUnitaryCusp π) v π.2.2).2.2.2 (hv _ (Multiset.mem_singleton_self _)) |>.1 (T.1 v)
  refine this.2 a ?_
  have e : AutomorphicTensorProduct.satI {TotallyRealFunctoriality.ofUnitaryCusp π} v = sa π v := Multiset.singleton_bind _ _
  rw [e]; exact ha
end TemperedComponents
theorem _root_.ModusPonensForm.ArtinDedekindSatoTate.mB (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (h1 : MBi) (h2 : MBf) : MaassEigenformCuspForm := by
  intro N lam f a hN hf ha
  obtain ⟨-, v₀, -⟩ := (MaassForm.stArith.2 _ MaassForm.stArith.1).2.2 2 Nat.prime_two
  obtain ⟨w⟩ : Nonempty (InfinitePlace MaassForm.RatAsTotallyRealField.K) := inferInstance
  have c := MaassForm.cb2 (S0 := {v₀}) (w := w) MaassForm.stArith MaassForm.stCuspQ MaassForm.stArith.1 (MaassForm.lev_one hN) hf.toIsMaass
  have w0 := MaassForm.isWeightZeroEigenfunction_adelicLift (S0 := {v₀}) (w := w) MaassForm.stArith MaassForm.stArith.1 (MaassForm.lev_one hN) hf.toIsMaass
  obtain ⟨ρ, R, hx, ψ, hψ, hn⟩ := AutomorphicTensorProduct.spec' _ c (MaassForm.ad_ne MaassForm.stArith MaassForm.stArith.1 (MaassForm.lev_one hN) hf.toIsMaass)
  let π : UC MaassForm.RatAsTotallyRealField.K := ⟨⟨2, CM.C0 CM.o2 heckeAbs ρ⟩, two_pos, 0, rfl, CM.cen_ext _ _ _⟩
  refine ⟨π, rfl, ?_, h1 {v₀} ρ _ lam c w0 ⟨ψ, hψ, hn⟩⟩
  filter_upwards [h2 N lam f a hN hf ha v₀ w ρ R hx, (ModusPonensForm.ArtinDedekindSatoTate.ConditionalTemperedness.temp hG) π (by norm_num [π])] with v ⟨α, _, e, s⟩ t
  exact ⟨α, t α (by change α ∈ AutomorphicTensorProduct.sat _; rw [e]; simp), e, s⟩
end ArtinSatoTate
end
section
namespace ArtinSatoTate
theorem _root_.ModusPonensForm.ArtinDedekindSatoTate.symmetricPowerLFunctions_of (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (h : Dir) : SymmetricPowerLFunctions₂ := lK ((ModusPonensForm.ArtinDedekindSatoTate.mB hG) (ModusPonensForm.ArtinDedekindSatoTate.mBi hG) (mBf plQ)) (ModusPonensForm.ArtinDedekindSatoTate.rankTwoTensorTransfer_holds₂ hG) wtE (pair poleOrd) fusion_rules_hold h (std plQ) plQ
theorem _root_.ModusPonensForm.ArtinDedekindSatoTate.satoTate_dir (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (h : Dir) : SatoTate := satoTate_of ((ModusPonensForm.ArtinDedekindSatoTate.symmetricPowerLFunctions_of hG) h) (pNT wiener_ikehara_chebyshev logDer logDerZ) unlog weyl
end ArtinSatoTate
end
section
namespace ArtinSatoTate
theorem _root_.ModusPonensForm.ArtinDedekindSatoTate.satoTate (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : SatoTate := (ModusPonensForm.ArtinDedekindSatoTate.satoTate_dir hG) (dir plQ)
end ArtinSatoTate
end
section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL
theorem _root_.ModusPonensForm.ConditionalMainTheorem.parU (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : UnramifiedParameterSatakeMatch := fun k _ π v => by
  have P : AutomorphicRepresentationsGL.LocalGLRepresentationTheorems := LocalLanglandsCorrespondence.recs.locP (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)
  have g : (π.1.2.loc v).Good := (LocalHarmonicAnalysis.locAll.1 _ _ π.1.2 v).1.1
  refine ⟨P.cas (WeilDeligneTheory.ptV k v) _ _ g, fun s => ?_⟩
  obtain ⟨z, h, -, -⟩ := Lt.hecke_ex LocalCoefficients.wlf P (x := WeilDeligneTheory.ptV k v) g s
  obtain ⟨α, a, e⟩ := Classical.epsilon_spec (p := fun t => ∃ α, HeckeM (π.1.2.loc v) α ∧ t = ms α) ⟨_, _, h, rfl⟩
  exact (Lt.hecke_sat LocalCoefficients.wlf P (x := WeilDeligneTheory.ptV k v) g a).2.trans e.symm
end RamanujanSelberg
end
section
namespace RamanujanSelberg
theorem _root_.ModusPonensForm.ConditionalMainTheorem.b2 (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : B2 := TemperedSatakeParameter.b2' ⟨ModusPonensForm.tensorProduct_hypotheses_of hG, (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)⟩
theorem _root_.ModusPonensForm.ConditionalMainTheorem.b3 (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : B3 := TemperedSatakeParameter.b3' ⟨ModusPonensForm.tensorProduct_hypotheses_of hG, (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)⟩
end RamanujanSelberg
end
section
namespace RamanujanSelberg
theorem _root_.ModusPonensForm.ConditionalMainTheorem.jacB (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : JacquetTemperedCasselmanBound := TemperedCasselmanBound₂.jacquetTemperedCasselmanBound_of_supercuspidalCorrespondence (ModusPonensForm.ConditionalTransfers.smfCoh hG) (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)
end RamanujanSelberg
end
section
set_option backward.isDefEq.respectTransparency false
namespace RamanujanSelberg
theorem _root_.ModusPonensForm.ConditionalMainTheorem.jacU (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : UnitaryJacquetSupportExponentZero := fun k _ π v h =>
  ((ModusPonensForm.ConditionalTransfers.smfCoh hG (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)).2 k (AutomorphicTensorProduct.cf π.1.2 π.2.1) v π.2.2).2.2.1.2
    (UnitaryJacquetExponent.sup (x := WeilDeligneTheory.ptV k v) π.2.1 (LocalHarmonicAnalysis.locAll.1 k _ π.1.2 v).1.1 h (AutomorphicTensorProduct.cc_unit π.2.2 v))
end RamanujanSelberg
end
section
open NumberField
namespace RamanujanSelberg
variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
theorem _root_.ModusPonensForm.ConditionalMainTheorem.conditional_inputs_conjunction (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : R2 F ∧ R3' F ∧ R4 F ∧ R3u F := by
  obtain ⟨f, _, _, _, _, _, s, -⟩ := mod.1 F F
  have t := transportAlongFieldIso_holds tr f F s
  exact ⟨t.1 ((ModusPonensForm.ConditionalMainTheorem.b2 hG) (ModusPonensForm.ConditionalMainTheorem.parU hG) parS satakeLocalComponentProperties_holds f (ModusPonensForm.main_theorem_of_hypothesis hG).c2 (ModusPonensForm.LL.LocalLanglandsConsequences.tensor hG).1), t.2.2.1 (((ModusPonensForm.ConditionalMainTheorem.b3 hG) (ModusPonensForm.ConditionalMainTheorem.parU hG) (ModusPonensForm.ConditionalMainTheorem.jacB hG)).2 f (ModusPonensForm.main_theorem_of_hypothesis hG).c3c),
    t.2.2.2 (b4 (ModusPonensForm.ConditionalMainTheorem.parU hG) parS f (ModusPonensForm.main_theorem_of_hypothesis hG).c4), t3u f F s fun π ⟨v, h⟩ =>
      ((ModusPonensForm.ConditionalMainTheorem.b3 hG) (ModusPonensForm.ConditionalMainTheorem.parU hG) (ModusPonensForm.ConditionalMainTheorem.jacB hG)).1 f π ((ModusPonensForm.main_theorem_of_hypothesis hG).c3c f π (.inl ⟨v, (ModusPonensForm.ConditionalMainTheorem.jacU hG) f π v h⟩))⟩
theorem _root_.ModusPonensForm.ConditionalMainTheorem.r5 (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : R5 F := g5 tr (fun f _ _ => b5 (ModusPonensForm.ConditionalMainTheorem.parU hG) f (ModusPonensForm.main_theorem_of_hypothesis hG).c5) F
variable (K : Type) [Field K] [NumberField K] [Algebra F K]
theorem _root_.ModusPonensForm.ConditionalMainTheorem.r16 (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (h : IsTotallyReal K ∨ IsCMField K) : R1 F K ∧ R6 F K := by
  obtain ⟨f, k, _, _, _, _, s, σ, i, c, a, b⟩ := mod.1 F K
  have t := t16 tr f k F K s σ c
  exact ⟨t.1 (b1 (ModusPonensForm.ConditionalMainTheorem.parU hG) parS unramifiedParameterInduction_holds f k i (h.imp a b) (ModusPonensForm.main_theorem_of_hypothesis hG)), t.2 (b6 (ModusPonensForm.ConditionalMainTheorem.parU hG) parS unramifiedParameterRestriction_holds f k i (h.imp a b) (ModusPonensForm.main_theorem_of_hypothesis hG))⟩
theorem _root_.ModusPonensForm.ConditionalMainTheorem.r3 (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (L : Type) [Field L] [NumberField L] [Algebra F L] [Algebra K L] [IsScalarTower F K L] [IsGalois F L]
    (h : Group.IsSolvable (L ≃ₐ[F] L)) : R3 K := by
  obtain ⟨f, k, l, _, _, _, ⟨σ⟩, a, b, c⟩ := mod.2 F K L h
  exact (transportAlongFieldIso_holds tr k K σ).2.1 fun π hn => ((ModusPonensForm.ConditionalMainTheorem.b3 hG) (ModusPonensForm.ConditionalMainTheorem.parU hG) (ModusPonensForm.ConditionalMainTheorem.jacB hG)).1 k π ((ModusPonensForm.main_theorem_of_hypothesis hG).c3b f k l a b c π hn)
end RamanujanSelberg
end
section
open NumberField
namespace RamanujanSelberg
theorem _root_.ModusPonensForm.ConditionalMainTheorem.main (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TotallyRealFunctorialityTheorem := fun F _ _ _ =>
  have e := representationToFormClauses_holds dnF up upS' rkL rks
  ⟨(e F).1 (ModusPonensForm.ConditionalMainTheorem.conditional_inputs_conjunction F hG).1, (e F).2.1 (ModusPonensForm.ConditionalMainTheorem.conditional_inputs_conjunction F hG).2.1 (ModusPonensForm.ConditionalMainTheorem.conditional_inputs_conjunction F hG).2.2.2, (e F).2.2.1 (ModusPonensForm.ConditionalMainTheorem.conditional_inputs_conjunction F hG).2.2.1, (e F).2.2.2.1 (ModusPonensForm.ConditionalMainTheorem.r5 F hG), fun K _ _ _ =>
    ⟨fun L _ _ _ _ _ _ h => (e K).2.2.2.2.1 (ModusPonensForm.ConditionalMainTheorem.r3 F K hG L h), fun h =>
      ⟨((e F).2.2.2.2.2 K).1 (ModusPonensForm.ConditionalMainTheorem.r16 F K hG h).1, ((e F).2.2.2.2.2 K).2 (ModusPonensForm.ConditionalMainTheorem.r16 F K hG h).2⟩⟩⟩
end RamanujanSelberg
end
