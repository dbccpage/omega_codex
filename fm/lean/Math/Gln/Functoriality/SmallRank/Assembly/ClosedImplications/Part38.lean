import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part03
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part11
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part23
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part35
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part36
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part37
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsDedekindDomain Polynomial
open scoped Matrix
noncomputable section
namespace DworkFamily.FontaineMazurIrreducibleVariants
variable {p n : ℕ} [Fact p.Prime] {F : Fld}
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurIrreducibleVariants.sysMain : DworkFamily.St.FontaineMazurCompatibleSystem := by
  intro n hn hn2
  obtain ⟨C, hC⟩ := (FurtherClosedImplications.DworkFamilyAutomorphy.fontaineMazurRegular_holds hGA1 hCoh hCRe htwistedSpectral) n hn hn2
  obtain ⟨C', hC'⟩ := AutomorphyLifting.Q.big_of_irreducible n hn.pos
  refine ⟨max C C', ?_⟩
  intro F _ _ φ₀ r H B p _ ιp μ rp hrep hcomp hp hz hrp hyp
  obtain ⟨hn', φ, hφ, hc, hi, B₀, hm⟩ :=
    autOfHyp (ι := ιp) hn hn2 (fun F _ _ => hC p F) (fun K R => hC' p K R) hp hz hyp
  refine ⟨hn', φ, hφ, hc, hi, fun l _ ι => ⟨B₀ ∪ B ∪ {l, p}, fun P v hP ho hv => ?_⟩⟩
  obtain ⟨o0, oB, ol, op⟩ := offParts (Fact.out : l.Prime) (Fact.out : p.Prime) ho
  obtain ⟨a, hs, hf⟩ := hm P v hP o0 hv
  refine ⟨a, hs, fun s fs => ?_⟩
  have e1 := (hcomp l ι P hP oB ol).2 s fs
  have e2 := (hcomp p ιp P hP oB op).2 s fs
  have e3 := hf s fs
  rw [hrp s⁻¹ (inv_mem fs.1)] at e3
  rw [e3, mapSymm] at e2
  rw [← symmMap ι (r l ι s⁻¹).val.charpoly, e1, ← e2]
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurIrreducibleVariants.trMain : DworkFamily.St.FontaineMazurTotallyRealResIrred := by
  intro n hn hn2
  obtain ⟨C, hC⟩ := (FurtherClosedImplications.DworkFamilyAutomorphy.X.T.fontaineMazurTotallyRealCyclotomic_holds hGA1 hCoh hCRe htwistedSpectral) n hn hn2
  obtain ⟨C', hC'⟩ := AutomorphyLifting.Q.big_of_irreducible n hn.pos
  refine ⟨max C C', ?_⟩
  intro p _ F _ _ ι μ r hp hz hrep polarization_condition hunr hpcr hreg hirr
  have hX : ∀ g ∈ Gal F, gen r g = 1 * AutomorphyLifting.LiftingStatements.gen r g * 1⁻¹ := fun g _ => by
    rw [one_mul, inv_one, mul_one]; rfl
  have hr : IsRep (Gal F) r := DworkFamily.SatakeParameterLemmas.lift_rep hrep hX
  obtain ⟨Z, hZ⟩ := polarization_condition
  obtain ⟨π, k, hu, -, ha⟩ := hC p F ι r μ (lt_of_le_of_lt (le_max_left _ _) hp)
    ⟨inferInstance, inferInstance⟩ hz hr (fun g hg => traceMult hrep hg (hZ g hg)) hunr hreg
    (fun P hP hlP => by
      obtain ⟨⟨F', le, fd, hc⟩, hd⟩ := hpcr P hP hlP
      exact ⟨⟨F', le, fd, ⟨fd, hP, hlP, hr.mono (inf_le_right.trans (Gal_anti le))⟩, hc⟩,
        ⟨inferInstance, hP, hlP, hr.mono inf_le_right⟩, hd⟩)
    (hC' p F r (lt_of_le_of_lt (le_max_right _ _) hp) inferInstance hr (irrOfRes hirr))
  obtain ⟨⟨m, hm, φ, hφ⟩, e, fs, -⟩ := RamanujanSelberg.up F ⟨⟨n, π⟩, hn.pos, hu⟩
  obtain rfl : m = n := e
  have fs' : ∀ v : AutomorphicTensorProduct.Pl F, (π.loc v).Sph → RamanujanSelberg.Sat v φ (AutomorphicTensorProduct.sat (π.loc v)) := fs
  obtain ⟨-, B, hB⟩ := ha
  refine ⟨φ, k, hφ, B, fun P v hP ho hv => ?_⟩
  obtain ⟨⟨_, s⟩, -, hf⟩ := hB P hP ho
  have e : (PolarisedDeformation.pt F P hP).v = v := HeightOneSpectrum.ext hv.symm
  have e3 := heckeHalf π k hP hv
  subst e
  refine ⟨_, fs' _ s, fun g hg => ?_⟩
  have g1 := (hf g hg).trans e3
  have g2 := congrArg (Polynomial.map ι.symm.toRingHom) g1
  rw [symmMap] at g2
  exact g2
end DworkFamily.FontaineMazurIrreducibleVariants
namespace DworkFamily.St
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurStatements₂.fontaineMazur_system_of_residually_irreducible : DworkFamily.St.FontaineMazurCompatibleSystem := (FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurIrreducibleVariants.sysMain hGA1 hCoh hCRe htwistedSpectral)
end DworkFamily.St
namespace DworkFamily.St
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurStatements₂.fontaineMazur_totallyReal_of_residually_irreducible : DworkFamily.St.FontaineMazurTotallyRealResIrred := (FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurIrreducibleVariants.trMain hGA1 hCoh hCRe htwistedSpectral)
end DworkFamily.St
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsDedekindDomain Polynomial Filter
open scoped Matrix
noncomputable section
namespace DworkFamily.FontaineMazurNonDvdTransfer
end DworkFamily.FontaineMazurNonDvdTransfer
namespace DworkFamily.St
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurStatements₂.fontaineMazurOddNonDvd_explicit : DworkFamily.St.FontaineMazurOddSmallPrime := DworkFamily.St.fontaineMazurOddNonDvd_explicit_of (FurtherClosedImplications.DworkFamilyAutomorphy.fontaineMazurOddNonDvd_holds hGA1 hCoh hCRe htwistedSpectral)
end DworkFamily.St
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily.DworkTraceIdentitySmallPrimes
open DworkFamily.F DworkFamily.FontaineMazurCoprimeCase
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurAllPrimes.fontaineMazurOddAllPrimes_pieces (hq : DworkPicardLefschetz.DoublePointCohomologyOdd) (hqu : DworkPicardLefschetz.DoublePointInertiaCharZeroOdd) (top : FontaineMazurOddStrongAssembly) (ci : DworkMonodromyCaseOneTrivialInertia)
    (bq : DworkMonodromyCaseOneTrivialInertia → DworkBigImageSmallPrimeStrong) (specialLinearLargeFieldBound_holds : SpecialLinearLargeFieldBound) (auxiliary_condition : DworkBigImageSmallPrimeStrong → SpecialLinearLargeFieldBound → DworkBigImageGoursatSmallPrime) (brauerNesbittIrreducibleAnyChar_holds : BrauerNesbittIrreducibleAnyChar)
    (res : DworkFamily.F.HilbertIrreducibilityGaloisForm₂ → TotallyRealModularity.ChebotarevDegreeOne₂ → BrauerNesbittIrreducibleAnyChar → DworkCurveStepOddSmallPrime) (sw : PrimeSwitchSmallPrime) (s0 : InitialReductionSmallPrime) : DworkFamily.FontaineMazurCoprimeCase.FontaineMazurOddSmallPrime :=
  have ⟨_, dC, dT, dF, q, tw, _⟩ := (FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurAllRanksInputs.stageEIn hGA1 hCoh hCRe htwistedSpectral)
  top (DworkPicardLefschetz.familyUnipotentOdd_of_doublePoint_charZero hq hqu) (auxiliary_condition (bq ci) specialLinearLargeFieldBound_holds) (res (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds brauerNesbittIrreducibleAnyChar_holds) sw dC dT dF q tw s0
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurAllPrimes.of_dworkMonodromyCaseOneTrivialInertia (ci : DworkMonodromyCaseOneTrivialInertia) : DworkFamily.FontaineMazurCoprimeCase.FontaineMazurOddSmallPrime :=
  (FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurAllPrimes.fontaineMazurOddAllPrimes_pieces hGA1 hCoh hCRe htwistedSpectral) DworkPicardLefschetz.Q.doublePointCohomologyOdd_holds DworkPicardLefschetz.Q.doublePointInertiaCharZeroOdd_holds fontaineMazurOddSmallPrime_reduction ci bigImageSmallPrime_of_case_one specialLinearLargeFieldBound_holds bigImageGoursatSmallPrime_of_bigImage brauerNesbittIrreducibleAnyChar_holds dworkCurveStepOddSmallPrime_of_chebotarev (FurtherClosedImplications.DworkFamilyAutomorphy.PrimeSwitching.primeSwitchIrreducible_smallPrime hGA1 hCoh hCRe htwistedSpectral) step0xS
end DworkFamily.DworkTraceIdentitySmallPrimes
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily.DworkTraceIdentitySmallPrimes
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurAllPrimes.fontaineMazurOddSmallPrime_holds : DworkFamily.FontaineMazurCoprimeCase.FontaineMazurOddSmallPrime := (FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurAllPrimes.of_dworkMonodromyCaseOneTrivialInertia hGA1 hCoh hCRe htwistedSpectral) case_one_exclusion_smallPrime
end DworkFamily.DworkTraceIdentitySmallPrimes
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsDedekindDomain Polynomial Filter
open scoped Matrix
noncomputable section
namespace DworkFamily.FontaineMazurSmallPrimeTransfer
end DworkFamily.FontaineMazurSmallPrimeTransfer
namespace DworkFamily.St
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurStatements₂.fontaineMazurOddSmallPrime_explicit : DworkFamily.St.FontaineMazurOddRankAdequate := DworkFamily.St.fontaineMazurOddSmallPrime_explicit_of (FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurAllPrimes.fontaineMazurOddSmallPrime_holds hGA1 hCoh hCRe htwistedSpectral)
end DworkFamily.St
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily.CyclotomicDegreeBound.FontaineMazurSqDegreeInputs
open DworkFamily.F DworkFamily.X DworkFamily.FontaineMazurAllRanks DworkFamily.CyclotomicDegreeBound
include hGA1 hCoh hCRe htwistedSpectral in
open AutomorphicTensorProduct.TensorProductFromCohomology in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.DworkAuxiliary.FontaineMazurSqDegreeInputs.stageSq : PrimeSwitchIrreducibleSqDegree ∧ DworkParameterChoiceSqDegree :=
  have h := hCoh
  have X : PolarisedDeformation.ChainHypotheses := (fun _ : _root_.UnitarySimilitudeShimura.HasCoh => (ModusPonensForm.lifting_hypotheses_bundle_of hGA1)) h
  have seed : SeedX := DworkFamily.AutomorphicInductionAllRanks.seedX_of X.S.sp X.S.desc AutomorphyLifting.E.at' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)
  have sw : PrimeSwitchIrreducibleSqDegree := primeSwitchIrreducibleSqDegree_of_clifford DworkFamily.ResidualMatchingAllRanks.cliffordCentralExtension_holds (FurtherClosedImplications.LF.X.liftMMain hGA1 hCRe htwistedSpectral) ((FurtherClosedImplications.LF.E.automorphy_lifting_split hGA1 hCRe) ((FurtherClosedImplications.LF.E.inp hGA1 hCRe) (FurtherClosedImplications.LF.spec htwistedSpectral))) (FurtherClosedImplications.LF.E.gal0Main hGA1 hCRe htwistedSpectral)
    seed (DworkFamily.T.crystallineLiftWeightsConstant_of_fontaineLaffaille X.R.flirr) AutomorphyLifting.E.at' PolarisedDeformation.K.ch PolarisedDeformation.K.sim PadicHodge.laws' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)
  have s0 : DworkParameterChoiceSqDegree := step0x2 DworkFamily.Z.existsSplitPrime_holds splitCyclotomicTower_holds (twistingCharacterExists_of_cmCharacterExistence DworkFamily.Z.stk DworkFamily.Z.chW (WeilDeligneTheory.cmCharacterExistence_of_cft ClassFieldsTheory.classFieldTheory_of_reciprocity)) DworkFamily.Z.polM
    TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.T.grothendieckQuasiUnipotence_holds PolarisedDeformation.flMain bigl bigWeX (DworkFamily.DeterminantClassAllRanks.modulus_choice_any_rank (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)) residualTwistRationalModel_holds
  ⟨sw, s0⟩
end DworkFamily.CyclotomicDegreeBound.FontaineMazurSqDegreeInputs
namespace DworkFamily
open DworkFamily.F
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.fontaineMazur_odd_rank_sqDegree : FontaineMazurOddRankSqDegree :=
  have ⟨_, dC, dT, dF, q, tw, _⟩ := (FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurAllRanksInputs.stageEIn hGA1 hCoh hCRe htwistedSpectral)
  have ⟨sw, s0⟩ := (FurtherClosedImplications.DworkFamilyAutomorphy.DworkAuxiliary.FontaineMazurSqDegreeInputs.stageSq hGA1 hCoh hCRe htwistedSpectral)
  CyclotomicDegreeBound.fontaineMazur_odd_sqDegree_of_familyUnipotentOdd (DworkPicardLefschetz.familyUnipotentOdd_of_doublePoint_charZero DworkPicardLefschetz.Q.doublePointCohomologyOdd_holds DworkPicardLefschetz.Q.doublePointInertiaCharZeroOdd_holds) (DworkFamily.DworkMonodromyAllRanks.goursat_structure_any_rank DworkFamily.DeterminantClassAllRanks.geometric_detClass_trivial_any_rank)
    (DworkFamily.ResidualMatchingAllRanks.DworkCurveStepFamily.dwork_curve_step_odd_of_chebotarev (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds) sw dC dT dF q tw s0
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.fontaineMazur_all_rank_sqDegree_of_disc (disc : DiscHyp) : FontaineMazurAllRankSqDegree :=
  have ⟨_, dC, dT, dF, q, tw, _⟩ := (FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurAllRanksInputs.stageEIn hGA1 hCoh hCRe htwistedSpectral)
  have ⟨sw, s0⟩ := (FurtherClosedImplications.DworkFamilyAutomorphy.DworkAuxiliary.FontaineMazurSqDegreeInputs.stageSq hGA1 hCoh hCRe htwistedSpectral)
  CyclotomicDegreeBound.fontaineMazur_all_sqDegree_of_familyUnipotentOdd (DworkPicardLefschetz.familyUnipotentOdd_of_doublePoint_charZero DworkPicardLefschetz.Q.doublePointCohomologyOdd_holds DworkPicardLefschetz.Q.doublePointInertiaCharZeroOdd_holds) (DworkFamily.DworkMonodromyAllRanks.goursat_structure_any_rank DworkFamily.DeterminantClassAllRanks.geometric_detClass_trivial_any_rank)
    (DworkFamily.ResidualMatchingAllRanks.DworkCurveStepFamily.dwork_curve_step_of_chebotarev_disc (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.DeterminantClassAllRanks.geometric_detClass_trivial_any_rank disc) sw dC dT dF q tw s0
end DworkFamily
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsDedekindDomain Polynomial Filter
open scoped Matrix
noncomputable section
namespace DworkFamily.FontaineMazurSqDegreeTransfer
end DworkFamily.FontaineMazurSqDegreeTransfer
namespace DworkFamily.St
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurStatements₂.fontaineMazur_odd_rank_sqDegree_explicit : DworkFamily.St.FontaineMazurOddRankSqDegree := DworkFamily.FontaineMazurSqDegreeTransfer.oddMain (FurtherClosedImplications.DworkFamilyAutomorphy.fontaineMazur_odd_rank_sqDegree hGA1 hCoh hCRe htwistedSpectral)
end DworkFamily.St
namespace DworkFamily.St
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurStatements₂.fontaineMazur_all_rank_sqDegree_explicit_of_disc (disc : DworkFamily.DiscHyp) : DworkFamily.St.FontaineMazurAllRankSqDegree := DworkFamily.FontaineMazurSqDegreeTransfer.allMain ((FurtherClosedImplications.DworkFamilyAutomorphy.fontaineMazur_all_rank_sqDegree_of_disc hGA1 hCoh hCRe htwistedSpectral) disc)
end DworkFamily.St
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily.FontaineMazurTheorems
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurTheorems.allStatements : St.FontaineMazurRegularWeights ∧ St.FontaineMazurConsecutiveWeights ∧ St.FontaineMazurOddRankAtLeastThree ∧ St.FontaineMazurOddRankSqDegree ∧ St.FontaineMazurOddPrimeRankResIrred ∧ St.FontaineMazurOddRankResIrred ∧ St.FontaineMazurConsecutiveResIrred ∧
    St.FontaineMazurCompatibleSystem ∧ St.FontaineMazurTotallyRealResIrred ∧ St.FontaineMazurOddSmallPrime ∧ St.FontaineMazurOddRankAdequate :=
  ⟨(FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurStatements₂.fontaineMazurRegular_statement_holds hGA1 hCoh hCRe htwistedSpectral), (FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurStatements₂.fontaineMazurConsecutive_statement_holds hGA1 hCoh hCRe htwistedSpectral), (FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurStatements₂.fontaineMazur_odd_rank hGA1 hCoh hCRe htwistedSpectral), (FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurStatements₂.fontaineMazur_odd_rank_sqDegree_explicit hGA1 hCoh hCRe htwistedSpectral), (FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurStatements₂.fontaineMazur_regular_of_residually_irreducible hGA1 hCoh hCRe htwistedSpectral), (FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurStatements₂.fontaineMazur_odd_rank_of_residually_irreducible hGA1 hCoh hCRe htwistedSpectral),
    (FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurStatements₂.fontaineMazur_consecutive_of_residually_irreducible hGA1 hCoh hCRe htwistedSpectral), (FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurStatements₂.fontaineMazur_system_of_residually_irreducible hGA1 hCoh hCRe htwistedSpectral), (FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurStatements₂.fontaineMazur_totallyReal_of_residually_irreducible hGA1 hCoh hCRe htwistedSpectral), (FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurStatements₂.fontaineMazurOddNonDvd_explicit hGA1 hCoh hCRe htwistedSpectral), (FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurStatements₂.fontaineMazurOddSmallPrime_explicit hGA1 hCoh hCRe htwistedSpectral)⟩
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurTheorems.allRanks (disc : DworkFamily.DiscHyp) : St.FontaineMazurRankGeThreeResIrred ∧ St.FontaineMazurAllRankSqDegree := ⟨(FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurStatements₂.fontaineMazur_all_rank_explicit_of_disc hGA1 hCoh hCRe htwistedSpectral) disc, (FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurStatements₂.fontaineMazur_all_rank_sqDegree_explicit_of_disc hGA1 hCoh hCRe htwistedSpectral) disc⟩
end DworkFamily.FontaineMazurTheorems
end
