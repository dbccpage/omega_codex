import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part02
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part36
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part37
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.BundledImplications.D.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsDedekindDomain Polynomial Filter
open scoped Matrix
noncomputable section
namespace DworkFamily.FontaineMazurSmallPrimeTransfer
end DworkFamily.FontaineMazurSmallPrimeTransfer
namespace DworkFamily.St
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.BundledFontaineMazurStatements.fontaineMazurOddSmallPrime_explicit : DworkFamily.St.FontaineMazurOddRankAdequate := DworkFamily.St.fontaineMazurOddSmallPrime_explicit_of (BundledImplications.D.BundledDworkFamilyAutomorphy.FontaineMazurOddAllPrimes.fontaineMazurOddSmallPrime_holds hGA1 hCoh hCRe htwistedSpectral)
end DworkFamily.St
end
end
section
variable (hGA1 : _root_.BundledImplications.D.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily.CyclotomicDegreeBound.FontaineMazurSqDegreeInputs
open DworkFamily.F DworkFamily.X DworkFamily.FontaineMazurAllRanks DworkFamily.CyclotomicDegreeBound
include hGA1 hCoh hCRe htwistedSpectral in
open AutomorphicTensorProduct.TensorProductFromCohomology in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.BundledStageImplication.FontaineMazurSqDegreeInputs.stageSq : PrimeSwitchIrreducibleSqDegree ∧ DworkParameterChoiceSqDegree :=
  have h := hCoh
  have X : PolarisedDeformation.ChainHypotheses := (fun _ : _root_.UnitarySimilitudeShimura.HasCoh => (BundledImplications.K.lifting_hypotheses_bundle_of hGA1.toA2)) h
  have seed : SeedX := DworkFamily.AutomorphicInductionAllRanks.seedX_of X.S.sp X.S.desc AutomorphyLifting.E.at' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)
  have sw : PrimeSwitchIrreducibleSqDegree := primeSwitchIrreducibleSqDegree_of_clifford DworkFamily.ResidualMatchingAllRanks.cliffordCentralExtension_holds (BundledImplications.D.P1.secondLiftMain hGA1.p1 hCRe htwistedSpectral) ((BundledImplications.D.P1.automorphyLiftingSplitEveryRank hGA1.p1 hCRe) ((BundledImplications.D.P1.liftingInputsEveryRank hGA1.p1 hCRe) (FurtherClosedImplications.LF.spec htwistedSpectral))) (BundledImplications.D.P1.galoisZeroMain hGA1.p1 hCRe htwistedSpectral)
    seed (DworkFamily.T.crystallineLiftWeightsConstant_of_fontaineLaffaille X.R.flirr) AutomorphyLifting.E.at' PolarisedDeformation.K.ch PolarisedDeformation.K.sim PadicHodge.laws' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)
  have s0 : DworkParameterChoiceSqDegree := step0x2 DworkFamily.Z.existsSplitPrime_holds splitCyclotomicTower_holds (twistingCharacterExists_of_cmCharacterExistence DworkFamily.Z.stk DworkFamily.Z.chW (WeilDeligneTheory.cmCharacterExistence_of_cft ClassFieldsTheory.classFieldTheory_of_reciprocity)) DworkFamily.Z.polM
    TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.T.grothendieckQuasiUnipotence_holds PolarisedDeformation.flMain bigl bigWeX (DworkFamily.DeterminantClassAllRanks.modulus_choice_any_rank (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)) residualTwistRationalModel_holds
  ⟨sw, s0⟩
end DworkFamily.CyclotomicDegreeBound.FontaineMazurSqDegreeInputs
namespace DworkFamily
open DworkFamily.F
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.fontaineMazur_odd_rank_sqDegree : FontaineMazurOddRankSqDegree :=
  have ⟨_, dC, dT, dF, q, tw, _⟩ := (BundledImplications.D.BundledDworkFamilyAutomorphy.FontaineMazurAllRanksInputs.stageEIn hGA1 hCoh hCRe htwistedSpectral)
  have ⟨sw, s0⟩ := (BundledImplications.D.BundledDworkFamilyAutomorphy.BundledStageImplication.FontaineMazurSqDegreeInputs.stageSq hGA1 hCoh hCRe htwistedSpectral)
  CyclotomicDegreeBound.fontaineMazur_odd_sqDegree_of_familyUnipotentOdd (DworkPicardLefschetz.familyUnipotentOdd_of_doublePoint_charZero DworkPicardLefschetz.Q.doublePointCohomologyOdd_holds DworkPicardLefschetz.Q.doublePointInertiaCharZeroOdd_holds) (DworkFamily.DworkMonodromyAllRanks.goursat_structure_any_rank DworkFamily.DeterminantClassAllRanks.geometric_detClass_trivial_any_rank)
    (DworkFamily.ResidualMatchingAllRanks.DworkCurveStepFamily.dwork_curve_step_odd_of_chebotarev (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds) sw dC dT dF q tw s0
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.fontaineMazur_all_rank_sqDegree_of_disc (disc : DiscHyp) : FontaineMazurAllRankSqDegree :=
  have ⟨_, dC, dT, dF, q, tw, _⟩ := (BundledImplications.D.BundledDworkFamilyAutomorphy.FontaineMazurAllRanksInputs.stageEIn hGA1 hCoh hCRe htwistedSpectral)
  have ⟨sw, s0⟩ := (BundledImplications.D.BundledDworkFamilyAutomorphy.BundledStageImplication.FontaineMazurSqDegreeInputs.stageSq hGA1 hCoh hCRe htwistedSpectral)
  CyclotomicDegreeBound.fontaineMazur_all_sqDegree_of_familyUnipotentOdd (DworkPicardLefschetz.familyUnipotentOdd_of_doublePoint_charZero DworkPicardLefschetz.Q.doublePointCohomologyOdd_holds DworkPicardLefschetz.Q.doublePointInertiaCharZeroOdd_holds) (DworkFamily.DworkMonodromyAllRanks.goursat_structure_any_rank DworkFamily.DeterminantClassAllRanks.geometric_detClass_trivial_any_rank)
    (DworkFamily.ResidualMatchingAllRanks.DworkCurveStepFamily.dwork_curve_step_of_chebotarev_disc (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.DeterminantClassAllRanks.geometric_detClass_trivial_any_rank disc) sw dC dT dF q tw s0
end DworkFamily
end
section
variable (hGA1 : _root_.BundledImplications.D.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsDedekindDomain Polynomial Filter
open scoped Matrix
noncomputable section
namespace DworkFamily.FontaineMazurSqDegreeTransfer
end DworkFamily.FontaineMazurSqDegreeTransfer
namespace DworkFamily.St
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.BundledFontaineMazurStatements.fontaineMazur_odd_rank_sqDegree_explicit : DworkFamily.St.FontaineMazurOddRankSqDegree := DworkFamily.FontaineMazurSqDegreeTransfer.oddMain (BundledImplications.D.BundledDworkFamilyAutomorphy.fontaineMazur_odd_rank_sqDegree hGA1 hCoh hCRe htwistedSpectral)
end DworkFamily.St
namespace DworkFamily.St
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.BundledFontaineMazurStatements.fontaineMazur_all_rank_sqDegree_explicit_of_disc (disc : DworkFamily.DiscHyp) : DworkFamily.St.FontaineMazurAllRankSqDegree := DworkFamily.FontaineMazurSqDegreeTransfer.allMain ((BundledImplications.D.BundledDworkFamilyAutomorphy.fontaineMazur_all_rank_sqDegree_of_disc hGA1 hCoh hCRe htwistedSpectral) disc)
end DworkFamily.St
end
end
section
variable (hGA1 : _root_.BundledImplications.D.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily.FontaineMazurTheorems
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.FontaineMazurTheorems.allStatements : St.FontaineMazurRegularWeights ∧ St.FontaineMazurConsecutiveWeights ∧ St.FontaineMazurOddRankAtLeastThree ∧ St.FontaineMazurOddRankSqDegree ∧ St.FontaineMazurOddPrimeRankResIrred ∧ St.FontaineMazurOddRankResIrred ∧ St.FontaineMazurConsecutiveResIrred ∧
    St.FontaineMazurCompatibleSystem ∧ St.FontaineMazurTotallyRealResIrred ∧ St.FontaineMazurOddSmallPrime ∧ St.FontaineMazurOddRankAdequate :=
  ⟨(BundledImplications.D.BundledDworkFamilyAutomorphy.BundledFontaineMazurStatements.fontaineMazurRegular_statement_bundled hGA1 hCoh hCRe htwistedSpectral), (BundledImplications.D.BundledDworkFamilyAutomorphy.BundledFontaineMazurStatements.fontaineMazurConsecutive_statement_bundled hGA1 hCoh hCRe htwistedSpectral), (BundledImplications.D.BundledDworkFamilyAutomorphy.BundledFontaineMazurStatements.fontaineMazur_odd_rank hGA1 hCoh hCRe htwistedSpectral), (BundledImplications.D.BundledDworkFamilyAutomorphy.BundledFontaineMazurStatements.fontaineMazur_odd_rank_sqDegree_explicit hGA1 hCoh hCRe htwistedSpectral), (BundledImplications.D.BundledDworkFamilyAutomorphy.BundledFontaineMazurStatements.fontaineMazur_regular_of_residually_irreducible hGA1 hCoh hCRe htwistedSpectral), (BundledImplications.D.BundledDworkFamilyAutomorphy.BundledFontaineMazurStatements.fontaineMazur_odd_rank_of_residually_irreducible hGA1 hCoh hCRe htwistedSpectral),
    (BundledImplications.D.BundledDworkFamilyAutomorphy.BundledFontaineMazurStatements.fontaineMazur_consecutive_of_residually_irreducible hGA1 hCoh hCRe htwistedSpectral), (BundledImplications.D.BundledDworkFamilyAutomorphy.BundledFontaineMazurStatements.fontaineMazur_system_of_residually_irreducible hGA1 hCoh hCRe htwistedSpectral), (BundledImplications.D.BundledDworkFamilyAutomorphy.BundledFontaineMazurStatements.fontaineMazur_totallyReal_of_residually_irreducible hGA1 hCoh hCRe htwistedSpectral), (BundledImplications.D.BundledDworkFamilyAutomorphy.BundledFontaineMazurStatements.fontaineMazurOddNonDvd_explicit hGA1 hCoh hCRe htwistedSpectral), (BundledImplications.D.BundledDworkFamilyAutomorphy.BundledFontaineMazurStatements.fontaineMazurOddSmallPrime_explicit hGA1 hCoh hCRe htwistedSpectral)⟩
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.FontaineMazurTheorems.allRanks (disc : DworkFamily.DiscHyp) : St.FontaineMazurRankGeThreeResIrred ∧ St.FontaineMazurAllRankSqDegree := ⟨(BundledImplications.D.BundledDworkFamilyAutomorphy.BundledFontaineMazurStatements.fontaineMazur_all_rank_explicit_of_disc hGA1 hCoh hCRe htwistedSpectral) disc, (BundledImplications.D.BundledDworkFamilyAutomorphy.BundledFontaineMazurStatements.fontaineMazur_all_rank_sqDegree_explicit_of_disc hGA1 hCoh hCRe htwistedSpectral) disc⟩
end DworkFamily.FontaineMazurTheorems
end
