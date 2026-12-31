import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part03
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part11
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part26
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part34
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 40000
noncomputable section
namespace AutomorphyLifting.TrivialMonodromyCompatibility.ParameterRestrictionAtPlace
variable {k K : Fld} [NumberField k] [NumberField K] {m : ℕ}
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.TotallyRealLocalGlobal.ParameterRestrictionAtPlace.twist_family_eq_parameter (τ : AutomorphicRepresentationsGL.Cusp k (Fin m)) (t) {P : Ideal Zb} (hP : P.IsMaximal) (g) :
    AutomorphicRepresentationsGL.CM.TransportedLocalInvariant (AutomorphicRepresentationsGL.CM.fam τ) t P g = Z (ptP k inferInstance P hP) (AutomorphicRepresentationsGL.Cusp.par (ptP k inferInstance P hP) τ) t g :=
  AutomorphicRepresentationsGL.CM.Tg_fam_eq_Z_par (LocalCoefficients.Det.parOps (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1)) τ t hP g
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.TotallyRealLocalGlobal.ParameterRestrictionAtPlace.par_res (h : k ≤ K) (τ : AutomorphicRepresentationsGL.Cusp k (Fin m)) (τK : AutomorphicRepresentationsGL.Cusp K (Fin m))
    (H : ∀ v w, AutomorphicRepresentationsGL.PlaceLiesOver₆ h v w → AutomorphicRepresentationsGL.Cusp.par (ptV K w) τK =
      AutomorphicRepresentationsGL.resP (ptV k v) (ptV K w) (WeilDeligneTheory.mv (ptV k v) (ptV K w)) (AutomorphicRepresentationsGL.Cusp.par (ptV k v) τ))
    {P : Ideal Zb} (hP : P.IsMaximal) :
    AutomorphicRepresentationsGL.Cusp.par (ptP K inferInstance P hP) τK =
      AutomorphicRepresentationsGL.resP (ptP k inferInstance P hP) (ptP K inferInstance P hP) 1 (AutomorphicRepresentationsGL.Cusp.par (ptP k inferInstance P hP) τ) :=
  AutomorphicRepresentationsGL.GaloisRepresentationBasics.Z_ext fun t g hg => by
    have hgK : g ∈ Gal K := ((LocalCoefficients.wlf.weil.le _).2 hg).2
    rw [z_res h hP _ t hgK, ← (FurtherClosedImplications.LF.TotallyRealLocalGlobal.ParameterRestrictionAtPlace.twist_family_eq_parameter hGA1), ← (FurtherClosedImplications.LF.TotallyRealLocalGlobal.ParameterRestrictionAtPlace.twist_family_eq_parameter hGA1)]
    exact transportedInvariant_restrict h τ τK H t hP hgK
end AutomorphyLifting.TrivialMonodromyCompatibility.ParameterRestrictionAtPlace
namespace AutomorphyLifting.TrivialMonodromyCompatibility
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.TotallyRealLocalGlobal.resPt : ResPt := fun _ _ _ _ h _ _ τ τK _ _ R _ hP => (FurtherClosedImplications.LF.TotallyRealLocalGlobal.ParameterRestrictionAtPlace.par_res hGA1) h τ τK R.1 hP
end AutomorphyLifting.TrivialMonodromyCompatibility
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField Polynomial
noncomputable section
namespace AutomorphyLifting.TrivialMonodromyCompatibility
namespace UnramifiedLocalGlobal
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.LF.TotallyRealLocalGlobal.UnramifiedLocalGlobal.satake_eq_satake_parameter₂ {K : Fld} [NumberField K] {m : ℕ} (hm : 0 < m) (τ : AutomorphicRepresentationsGL.Cusp K (Fin m)) (P : Ideal Zb)
    (hP : P.IsMaximal) (hs : (τ.loc (ptP K inferInstance P hP).v).Sph) :
    AutomorphicTensorProduct.sat (τ.loc (ptP K inferInstance P hP).v) = SymmetricPowerDeduction.Loc.sat (AutomorphicRepresentationsGL.Cusp.par (ptP K inferInstance P hP) τ) := by
  have I := AutomorphicTensorProduct.TensorProductFromCohomology.tensorProduct_hypotheses_of hCoh
  obtain ⟨_, _, _, _, _, _, _, _, _, sp, _⟩ := I.glob K m τ (ptP K inferInstance P hP).v hm
  obtain ⟨⟨α, a, -⟩, -⟩ := sp hs
  rw [AutomorphicTensorProduct.sat_of_hecke a]
  exact ((LocalCoefficients.hecke_recUnramifiedFrobenius_of_supercuspidal (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) (ptP K inferInstance P hP) _ _ α
    (LocalCoefficients.locF_holds _ _ τ (ptP K inferInstance P hP).v).1.1 a).2.1).symm
end UnramifiedLocalGlobal
include hGA1 hCoh htwistedSpectral in
open UnramifiedLocalGlobal in
theorem _root_.FurtherClosedImplications.LF.TotallyRealLocalGlobal.sphTR : UnramifiedCompatibilityTotallyReal := by
  intro l m _ ι K _ _ τ r P hP hm ra d a ss hl hU
  obtain ⟨r', hr', ss', hF⟩ := (FurtherClosedImplications.GaloisRepImplications.Top.galoisTotallyRealSelfDual_holds₃ hGA1 htwistedSpectral) K l ι m τ hm ra d
  have a' : AutomorphyLifting.E.IsAttachedHalfExponent τ ι (AutomorphyLifting.E.hf m) r' := by
    obtain ⟨B, hB⟩ := PolarisedDeformation.ka.sph_AE τ
    refine ⟨hr', insert l B, fun Q hQ ho => ?_⟩
    have s := hB Q hQ fun p hp => ho p (Finset.mem_insert_of_mem hp)
    have hl' : (l : Zb) ∉ Q := ho l (Finset.mem_insert_self _ _) Fact.out
    have hw : (PolarisedDeformation.pt K Q hQ).v ∉ UnitaryTraceFormula.ovP K l := fun hmem => hl' (by
      have : algebraMap (𝓞 K) Zb (l : 𝓞 K) ∈ Q := hmem
      simpa using this)
    obtain ⟨_, s1⟩ := s
    refine ⟨⟨hQ, s1⟩, ?_⟩
    rw [AutomorphyLifting.X.AttachedRepRestriction.hp_HP hm τ hQ (PolarisedDeformation.pt K Q hQ).v rfl _ rfl]
    exact hF _ ⟨Q, hQ, rfl⟩ hw s1
  have iso : AutomorphyLiftingStatement.Iso (Gal K) (gen r') (gen r) := AutomorphyLifting.X.AttachedRepRestriction.iso_res le_rfl a a.1 ss a' ss'
  have sph := ((LocalCoefficients.Det.parOps (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1)) m (ptP K inferInstance P hP) τ).2.2.2.2.2.1.2 hU
  have hw : (ptP K inferInstance P hP).v ∉ UnitaryTraceFormula.ovP K l := fun hmem => hl (by
    have : algebraMap (𝓞 K) Zb (l : 𝓞 K) ∈ P := hmem
    simpa using this)
  have fr := hF (ptP K inferInstance P hP).v ⟨P, hP, rfl⟩ hw sph
  have rq' : AutomorphicRepresentationsGL.IsRepQ (ptP K inferInstance P hP).D (gen r') := AutomorphicRepresentationsGL.isRep_genericFibre (hr'.mono inf_le_right)
  have e1 := AutomorphicRepresentationsGL.weilDeligneFacts_holds.iso l m (ptP K inferInstance P hP) ι (gen r') (gen r) hl rq' (iso.mono inf_le_right)
  rw [← e1]
  have un : Unram (ptP K inferInstance P hP).k (ptP K inferInstance P hP).P (gen r') := fun g hg => by
    simp [gen, fr.1 g hg]
  have uW := (AutomorphicRepresentationsGL.weilDeligneFacts_holds.unr l m (ptP K inferInstance P hP) ι (gen r') hl rq').2 un
  obtain ⟨φ, hφ⟩ := TotallyRealModularity.FrobeniusRootsBaseChange.exists_frob (ptP K inferInstance P hP)
  have c1 := AutomorphicRepresentationsGL.weilDeligneFacts_holds.frob l m (ptP K inferInstance P hP) ι (gen r') hl rq' uW φ hφ
  rw [fr.2 φ hφ, ← AutomorphyLifting.X.AttachedRepRestriction.hp_HP hm τ hP (ptP K inferInstance P hP).v rfl _ rfl, hp_polyOf] at c1
  have sW := (congrArg Polynomial.roots c1).symm
  rw [polyOf_roots, polyOf_roots] at sW
  refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.unr_ext uW (AutomorphicRepresentationsGL.GaloisRepresentationBasics.unr_shift _ |>.2 hU) ?_
  rw [sW, AutomorphicRepresentationsGL.GaloisRepresentationBasics.sat_shift, ← (FurtherClosedImplications.LF.TotallyRealLocalGlobal.UnramifiedLocalGlobal.satake_eq_satake_parameter₂ hGA1 hCoh) hm τ P hP sph]
  refine Multiset.map_congr rfl fun α _ => ?_
  rw [mul_comm]
  congr 2
  simp only [AutomorphyLifting.E.hf, Nat.cast_sub hm]
  push_cast
  ring
end AutomorphyLifting.TrivialMonodromyCompatibility
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AutomorphyLifting.TrivialMonodromyCompatibility
include hGA1 hCoh htwistedSpectral in
theorem _root_.FurtherClosedImplications.LF.TotallyRealLocalGlobal.localGlobalTotallyReal_holds₂ : LocalGlobalTrivialMonodromyTotallyReal := (FurtherClosedImplications.LF.TotallyRealLocalGlobal.LocalGlobalTotallyRealAssembly.localGlobalTotallyReal_of hGA1) localParameterFromTraces_holds weilDeligneTraceCharacter_holds trivialMonodromyPotentiallyUnramified_holds (FurtherClosedImplications.LF.TotallyRealLocalGlobal.resPt hGA1) selfDualIsUnitary_holds (FurtherClosedImplications.LF.TotallyRealLocalGlobal.sphTR hGA1 hCoh htwistedSpectral)
end AutomorphyLifting.TrivialMonodromyCompatibility
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace AutomorphyLifting.Q
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
namespace IrreducibleLiftingCorollaries
end IrreducibleLiftingCorollaries
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.LF.Q.anyWeightLiftingIrreducible_of (hB : BigImageOfIrreducible) : AnyWeightLiftingIrreducible := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun l _ K _ _ ι π r R h _ h1 => absurd h1 (by omega)⟩
  obtain ⟨C, hC⟩ := hB n hn
  exact ⟨C, fun l _ K _ _ ι π r R h hl h1 h2 h3 h4 h5 h6 h7 h8 =>
    (FurtherClosedImplications.LF.X.liftWFMain hGA1 hCRe htwistedSpectral) l n K ι π r R h h1 h2 h3 h4 h5 (IrreducibleLiftingCorollaries.liftingHypotheses_of_irreducible hC hl h6) h7 h8⟩
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.LF.Q.monodromyLiftingIrreducible_of (hB : BigImageOfIrreducible) : MonodromyLiftingIrreducible := by
  intro n
  obtain ⟨C₁, h₁⟩ := (FurtherClosedImplications.LF.X.liftMFMain hGA1 hCRe htwistedSpectral) n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun l _ K _ _ ι π r R h _ h1 => absurd h1 (by omega)⟩
  obtain ⟨C₂, h₂⟩ := hB n hn
  exact ⟨max C₁ C₂, fun l _ K _ _ ι π r R h hl h1 h2 h3 h4 h5 h6 h7 =>
    h₁ l K ι π r R h (lt_of_le_of_lt (le_max_left _ _) hl) h1 h2 h3 h4 h5
      (IrreducibleLiftingCorollaries.liftingHypotheses_of_irreducible h₂ (lt_of_le_of_lt (le_max_right _ _) hl) h6) h7⟩
end AutomorphyLifting.Q
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
noncomputable section
namespace AutomorphyLifting.Q
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.LF.Q.anyWeightLiftingIrreducible_holds : AnyWeightLiftingIrreducible := (FurtherClosedImplications.LF.Q.anyWeightLiftingIrreducible_of hGA1 hCRe htwistedSpectral) big_of_irreducible
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.LF.Q.monodromyLiftingIrreducible_holds : MonodromyLiftingIrreducible := (FurtherClosedImplications.LF.Q.monodromyLiftingIrreducible_of hGA1 hCRe htwistedSpectral) big_of_irreducible
end AutomorphyLifting.Q
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily.FontaineMazurAllRanksInputs
open DworkFamily.F DworkFamily.X DworkFamily.FontaineMazurAllRanks
include hGA1 hCoh hCRe htwistedSpectral in
open AutomorphicTensorProduct.TensorProductFromCohomology in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurAllRanksInputs.stageEIn : PrimeSwitchIrreducible ∧ AutomorphyDescentAllRanks ∧ AutomorphicTowerDescent ∧ AutomorphicCMFieldDescent ∧ QuadraticStepKeepsDisjoint ∧ BigImageTwistStable ∧ DworkParameterChoice :=
  have h := hCoh
  have O : TotallyRealFunctoriality.Open := (fun _ : _root_.UnitarySimilitudeShimura.HasCoh => (ModusPonensForm.LL.LocalLanglandsConsequences.op hGA1)) h
  have Z' : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1)
  have I : AutomorphicTensorProduct.In := tensorProduct_hypotheses_of h
  have X : PolarisedDeformation.ChainHypotheses := (fun _ : _root_.UnitarySimilitudeShimura.HasCoh => (ModusPonensForm.lifting_hypotheses_bundle_of hGA1)) h
  have dT : AutomorphicTowerDescent := automorphicTowerDescent_of_DeT0_of_Up (FurtherClosedImplications.LF.E.auxiliary_main_statement_holds hGA1 hCRe htwistedSpectral) lifting_auxiliary_third_holds
  have dC : AutomorphyDescentAllRanks := brauer_descent_anyRank dT (AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas Z')) I (SolubleTowers.mtA I SolubleTowers.art) SolubleTowers.art O.aiW
    (fun K _ h => PolarisedDeformation.fd_cm K h) BaseChangeAndInduction.Main.poleX lifting_auxiliary_first_holds global_property_holds SP_gammaComparisonOverExtensions rankinSelberg_functional_equation_holds
    (fun _ _ _ π => RankinSelbergTheory.WhittakerModels.same_self π) godement_jacquet_holds rankinSelberg_auxiliary_hypothesis
  have dF : AutomorphicCMFieldDescent := automorphicCMFieldDescent_of_weakBaseChange O.op4.op1.dn (FurtherClosedImplications.LF.E.gal0Main hGA1 hCRe htwistedSpectral) SP_unitaryIsobaricStrongMultiplicityOne weakLiftFormalProperties_holds O.bcW global_property_holds exponent_finite_place_holds BaseChangeAndInduction.Main.archimedeanBaseChange_holds
    AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF
  have seed : SeedX := DworkFamily.AutomorphicInductionAllRanks.seedX_of X.S.sp X.S.desc AutomorphyLifting.E.at' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)
  have sw : PrimeSwitchIrreducible := primeSwitchIrreducible_of_onCyclotomic (primeSwitchIrreducibleOnCyclotomic_of_clifford DworkFamily.ResidualMatchingAllRanks.cliffordCentralExtension_holds (FurtherClosedImplications.LF.X.liftMMain hGA1 hCRe htwistedSpectral) ((FurtherClosedImplications.LF.E.automorphy_lifting_split hGA1 hCRe) ((FurtherClosedImplications.LF.E.inp hGA1 hCRe) (FurtherClosedImplications.LF.spec htwistedSpectral))) (FurtherClosedImplications.LF.E.gal0Main hGA1 hCRe htwistedSpectral)
    seed (DworkFamily.T.crystallineLiftWeightsConstant_of_fontaineLaffaille X.R.flirr) AutomorphyLifting.E.at' PolarisedDeformation.K.ch PolarisedDeformation.K.sim PadicHodge.laws' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p))
  have s0 : DworkParameterChoice := step0x DworkFamily.Z.existsSplitPrime_holds splitCyclotomicTower_holds (twistingCharacterExists_of_cmCharacterExistence DworkFamily.Z.stk DworkFamily.Z.chW (WeilDeligneTheory.cmCharacterExistence_of_cft ClassFieldsTheory.classFieldTheory_of_reciprocity)) DworkFamily.Z.polM
    TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.T.grothendieckQuasiUnipotence_holds PolarisedDeformation.flMain bigl bigWeX (DworkFamily.DeterminantClassAllRanks.modulus_choice_any_rank (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)) residualTwistRationalModel_holds
  ⟨sw, dC, dT, dF, quadraticStepKeepsDisjoint_of_quad AutomorphicTensorProduct.quad' PolarisedDeformation.flMain, big_image_twist_stable, s0⟩
end DworkFamily.FontaineMazurAllRanksInputs
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily
open DworkFamily.F
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.fontaineMazur_odd_of_doublePoint (hq : DworkPicardLefschetz.DoublePointCohomologyOdd) (hqu : DworkPicardLefschetz.DoublePointInertiaCharZeroOdd) : FontaineMazurOddRankAtLeastThree :=
  have ⟨sw, dC, dT, dF, q, tw, s0⟩ := (FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurAllRanksInputs.stageEIn hGA1 hCoh hCRe htwistedSpectral)
  DworkFamily.FontaineMazurAllRanks.fontaineMazur_odd_of_familyUnipotentOdd (DworkPicardLefschetz.familyUnipotentOdd_of_doublePoint_charZero hq hqu) (DworkFamily.DworkMonodromyAllRanks.goursat_structure_any_rank DworkFamily.DeterminantClassAllRanks.geometric_detClass_trivial_any_rank)
    (DworkFamily.ResidualMatchingAllRanks.DworkCurveStepFamily.dwork_curve_step_odd_of_chebotarev (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds) sw dC dT dF q tw s0
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.fontaineMazur_all_of_doublePoint_disc (hq : DworkPicardLefschetz.DoublePointCohomologyOdd) (hqu : DworkPicardLefschetz.DoublePointInertiaCharZeroOdd) (disc : DiscHyp) : FontaineMazurRankAtLeastThree :=
  have ⟨sw, dC, dT, dF, q, tw, s0⟩ := (FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurAllRanksInputs.stageEIn hGA1 hCoh hCRe htwistedSpectral)
  DworkFamily.FontaineMazurAllRanks.fontaineMazur_all_of_familyUnipotentOdd (DworkPicardLefschetz.familyUnipotentOdd_of_doublePoint_charZero hq hqu) (DworkFamily.DworkMonodromyAllRanks.goursat_structure_any_rank DworkFamily.DeterminantClassAllRanks.geometric_detClass_trivial_any_rank)
    (DworkFamily.ResidualMatchingAllRanks.DworkCurveStepFamily.dwork_curve_step_of_chebotarev_disc (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.DeterminantClassAllRanks.geometric_detClass_trivial_any_rank disc) sw dC dT dF q tw s0
end DworkFamily
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)
noncomputable section
namespace DworkFamily.FontaineMazurCoprimeCase.PrimeSwitchFiniteInertia
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.F.CyclotomicInductionSwitch DworkFamily.X DworkFamily.FontaineMazurAllRanks DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction DworkFamily.ClearedFamilyPolarisation DworkFamily.FiniteOrderTwist
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {C : ℕ} {L : Fld} [NumberField L] {c : Qb}
  {r : Rep n (Ol p)} {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {Lp : Fld} {τ : Qb}
  {η : G → (kl p)ˣ} {η' : G → (kl l)ˣ} {D₀ : Set (Ideal Zb)} {e m : ℕ} {c₁ τ₁ : Zb} {B : Finset ℕ} {μ : HodgeTateWeightFamily p}
end DworkFamily.FontaineMazurCoprimeCase.PrimeSwitchFiniteInertia
namespace DworkFamily.FontaineMazurCoprimeCase
open DworkFamily.F DworkFamily.X DworkFamily.FontaineMazurAllRanks
include hGA1 hCoh hCRe htwistedSpectral in
open AutomorphicTensorProduct.TensorProductFromCohomology in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.PrimeSwitching.primeSwitchIrreducible_smallPrime : PrimeSwitchSmallPrime :=
  have h := hCoh
  have K : PolarisedDeformation.ChainHypotheses := (fun _ : _root_.UnitarySimilitudeShimura.HasCoh => (ModusPonensForm.lifting_hypotheses_bundle_of hGA1)) h
  have seed : SeedX := DworkFamily.AutomorphicInductionAllRanks.seedX_of K.S.sp K.S.desc AutomorphyLifting.E.at' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)
  PrimeSwitchFiniteInertia.swS DworkFamily.ResidualMatchingAllRanks.cliffordCentralExtension_holds (FurtherClosedImplications.LF.X.liftWMain hGA1 hCRe htwistedSpectral) ((FurtherClosedImplications.LF.E.automorphy_lifting_split hGA1 hCRe) ((FurtherClosedImplications.LF.E.inp hGA1 hCRe) (FurtherClosedImplications.LF.spec htwistedSpectral))) (FurtherClosedImplications.LF.E.gal0Main hGA1 hCRe htwistedSpectral) seed (DworkFamily.T.crystallineLiftWeightsConstant_of_fontaineLaffaille K.R.flirr)
    AutomorphyLifting.E.at' PolarisedDeformation.K.ch PolarisedDeformation.K.sim PadicHodge.laws' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)
end DworkFamily.FontaineMazurCoprimeCase
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily.FontaineMazurCoprimeCase
open DworkFamily.F
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.PrimeSwitching.fontaineMazurOddNonDvd_pieces (hq : DworkPicardLefschetz.DoublePointCohomologyOdd) (hqu : DworkPicardLefschetz.DoublePointInertiaCharZeroOdd) (top : FontaineMazurOddNonDvdAssembly) (ci : DworkMonodromyCaseOneSmallPrime)
    (bq : DworkMonodromyCaseOneSmallPrime → DworkBigImageSmallPrime) (specialLinearLargeFieldBound_holds : SpecialLinearLargeFieldBound) (auxiliary_condition : DworkBigImageSmallPrime → SpecialLinearLargeFieldBound → DworkBigImageGoursatNonDvd) (brauerNesbittIrreducibleAnyChar_holds : BrauerNesbittIrreducibleAnyChar)
    (res : DworkFamily.F.HilbertIrreducibilityGaloisForm₂ → TotallyRealModularity.ChebotarevDegreeOne₂ → BrauerNesbittIrreducibleAnyChar → DworkCurveStepOddSmallPrime) (sw : PrimeSwitchSmallPrime) (s0 : InitialReductionSmallPrime) : FontaineMazurOddNonDvd :=
  have ⟨_, dC, dT, dF, q, tw, _⟩ := (FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurAllRanksInputs.stageEIn hGA1 hCoh hCRe htwistedSpectral)
  top (DworkPicardLefschetz.familyUnipotentOdd_of_doublePoint_charZero hq hqu) (auxiliary_condition (bq ci) specialLinearLargeFieldBound_holds) (res (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds brauerNesbittIrreducibleAnyChar_holds) sw dC dT dF q tw s0
end DworkFamily.FontaineMazurCoprimeCase
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily.FontaineMazurCoprimeCase
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.PrimeSwitching.fontaineMazurOddNonDvd_of_doublePoint (hq : DworkPicardLefschetz.DoublePointCohomologyOdd) (hqu : DworkPicardLefschetz.DoublePointInertiaCharZeroOdd) : FontaineMazurOddNonDvd :=
  (FurtherClosedImplications.DworkFamilyAutomorphy.PrimeSwitching.fontaineMazurOddNonDvd_pieces hGA1 hCoh hCRe htwistedSpectral) hq hqu fontaineMazurOddNonDvd_reduction case_one_exclusion_nonDvd bigImageNonDvd_of_case_one_alt specialLinearLargeFieldBound_holds bigImageGoursatNonDvd_of_bigImage brauerNesbittIrreducibleAnyChar_holds dworkCurveStepOddSmallPrime_of_chebotarev (FurtherClosedImplications.DworkFamilyAutomorphy.PrimeSwitching.primeSwitchIrreducible_smallPrime hGA1 hCoh hCRe htwistedSpectral) step0xS
end DworkFamily.FontaineMazurCoprimeCase
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.fontaineMazur_odd_rank : FontaineMazurOddRankAtLeastThree := (FurtherClosedImplications.DworkFamilyAutomorphy.fontaineMazur_odd_of_doublePoint hGA1 hCoh hCRe htwistedSpectral) DworkPicardLefschetz.Q.doublePointCohomologyOdd_holds DworkPicardLefschetz.Q.doublePointInertiaCharZeroOdd_holds
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.fontaineMazur_all_rank_of_disc (disc : DiscHyp) : FontaineMazurRankAtLeastThree := (FurtherClosedImplications.DworkFamilyAutomorphy.fontaineMazur_all_of_doublePoint_disc hGA1 hCoh hCRe htwistedSpectral) DworkPicardLefschetz.Q.doublePointCohomologyOdd_holds DworkPicardLefschetz.Q.doublePointInertiaCharZeroOdd_holds disc
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.fontaineMazurOddNonDvd_holds : FontaineMazurCoprimeCase.FontaineMazurOddNonDvd := (FurtherClosedImplications.DworkFamilyAutomorphy.PrimeSwitching.fontaineMazurOddNonDvd_of_doublePoint hGA1 hCoh hCRe htwistedSpectral) DworkPicardLefschetz.Q.doublePointCohomologyOdd_holds DworkPicardLefschetz.Q.doublePointInertiaCharZeroOdd_holds
end DworkFamily
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily
namespace St
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurStatements₂.fontaineMazur_odd_rank : St.FontaineMazurOddRankAtLeastThree := St.fontaineMazur_odd_rank_of (FurtherClosedImplications.DworkFamilyAutomorphy.fontaineMazur_odd_rank hGA1 hCoh hCRe htwistedSpectral)
end St
namespace St
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurStatements₂.fontaineMazur_all_rank_explicit_of_disc (disc : DiscHyp) : St.FontaineMazurRankGeThreeResIrred := St.fontaineMazur_all_ranks_resIrred_of ((FurtherClosedImplications.DworkFamilyAutomorphy.fontaineMazur_all_rank_of_disc hGA1 hCoh hCRe htwistedSpectral) disc)
end St
end DworkFamily
end
