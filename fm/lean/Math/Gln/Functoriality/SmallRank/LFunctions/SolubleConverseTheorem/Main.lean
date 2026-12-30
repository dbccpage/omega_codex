import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.ArtinAndTensorProducts
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverseTheorem.Main
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverseTheorem.RankTwo
import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.UnramifiedParameters
import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.SmallParameters
import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.SupercuspidalTempered
import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.LocalFactorInductivity
import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.GlobalFunctionalEquation
import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.ParameterFamilies
import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.HeckeCharacterConstruction
import Gln.Functoriality.SmallRank.LFunctions.TateThesis.ComplexPrincipalSeries
import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.ComplexPlaces
import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.TateMethod
import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.TotallyComplexSums
section
namespace SolubleTowers.N
open SolubleTowers.M SolubleTowers.Cv UnitaryConverseTheorem.SolubleBaseChangeInduction
theorem converse_auxiliary_statement_holds : TpS := tpS fieldX tpInf infO tU tB automorphic_induction_statement_holds bco locEx (CMBaseChange.ramanujan_almost_all_rank_le_five O.core) t4f t4i I LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
variable (W : WsA) (X : ExactLiftsAreWeakLifts) (Y : SyA) (D : DeepEx)
include W in
theorem globalFunctionalEquationOfPair_holds₂ : GlobalFunctionalEquationOfPair := gFE localFactorInductivity_holds hx I LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal W
include W X Y D
theorem cvp : CvP := cvP I LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal Y D W X ac
theorem conv' : Conv :=
  conv (converseRankGeThree_of_functionalEquation (converseTheoremUnitary_of_simpleSupercuspidal SimpleTraceFormula.simpleSupercuspidal_types I) (cvp W X Y D) (cvD LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) converse_auxiliary_statement_holds (globalFunctionalEquationOfPair_holds₂ W) (monomialLocalFactor_holds LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) (supportsToSystems_of_correspondence I LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal W) O.op4.ac
      SimpleTraceFormula.simpleSupercuspidal_types twF)
    (converseRankTwo_of_functionalEquation I LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal converseTheoremRankTwoUnitary_holds BaseChangeAndInduction.psc (cvp W X Y D) (cvD LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) (globalFunctionalEquationOfPair_holds₂ W) (monomialLocalFactor_holds LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) (supportsToSystems_of_correspondence I LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal W) xH W Y twF)
theorem conv1A (A : G1A) : ConverseTheoremRankOne := converseRankOne_of_hypotheses I LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal A (cvp W X Y D) (globalFunctionalEquationOfPair_holds₂ W) W xH twF
end SolubleTowers.N
end
section
namespace SolubleTowers.N
theorem g1A : SolubleTowers.Cv.G1A := SolubleTowers.RankOneConverseTate.trans (SolubleTowers.RankOneConverseTate.tM SolubleTowers.RankOneConverseTate.totallyComplexSumsConverge_holds (SolubleTowers.RankOneConverseTate.fEn SolubleTowers.RankOneConverseTate.eul SolubleTowers.RankOneConverseTate.fourier_rapid_decay_of_test_function) SolubleTowers.RankOneConverseTate.fourier_rapid_decay_of_test_function)
theorem converseRankOne_of_systems (W : WsA) (X : ExactLiftsAreWeakLifts) (Y : SyA) (D : DeepEx) : ConverseTheoremRankOne := conv1A W X Y D g1A
end SolubleTowers.N
end
