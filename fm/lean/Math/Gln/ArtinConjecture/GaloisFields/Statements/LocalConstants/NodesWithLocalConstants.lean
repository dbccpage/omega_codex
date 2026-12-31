import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.MainTheoremsReduction
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.ParameterComparison
import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.DeligneLocalConstants
import Gln.Functoriality.Statements.Statements.LocalLanglands.Consistency
set_option autoImplicit false
namespace ArtinGalois.LocalConstantReductions
open ArtinGalois.Pair ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.InducedDatumApproximation ArtinGalois.E ArtinGalois.InducedConverseTheorem ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction ArtinGalois.AutomorphicParameterComparison
def GammaQuotientOfLocalConstants : Prop := DeligneLocalConstants.Loc → Main → Base → OpsEx → LocalGammaQuotientConstant
def SmallParameterOfLocalConstants : Prop := DeligneLocalConstants.Loc → LocalCorrespondence.LLC → DeligneHenniartStability → SmallParameterNoCommonPole → PolesDetermineSmallParameter → DetEq → LocalGammaQuotientConstant → ParameterEqOfGammaFactorEq
def NCondInd : Prop := DeligneLocalConstants.Loc → LocalCorrespondence.LLC → OpsEx → CondInd
def NCondInd2 : Prop := DeligneLocalConstants.Loc → LocalCorrespondence.LLC → OpsEx → CondInd2
def NFunGam : Prop := DeligneLocalConstants.Loc → LocalCorrespondence.LLC → FunGam
def NSwap0 : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → Deep → FunGam → FunSum → SmallParameterNoCommonPole → ParameterEqOfGammaFactorEq → LocalTwistFactorExchange
def NOpsFE : Prop := DeligneLocalConstants.Loc → LocalCorrespondence.LLC → OpsEx → FunctionalEquationOperations₂
def NFunSum : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → FunSum
def MonomialSmallReduction : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → FunSum → MonomialSmallFunctional
def InducibleBaseChangeOfLocalConstants : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → FunSum → ConverseTheoremLocalTwists → RamanujanRealPlaceRational → L1c → CondInd2 → LocalTwistFactorExchange → WeakInductionBaseChangeTransfer → InducibleGaloisBaseChange
def WeakInductionTwistReduction : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → FunSum → CondInd → Swap → WeakInductionBaseChangeTransfer → ∀ t, LocalGlobalCompatibilityInputs.Conv t → WeakInductionBaseChangeOfTwists t
def ExactInductionTwistReduction : Prop := DeligneLocalConstants.Loc → Main → Base → RankinSelbergNice → Ops → Deep → CondInd → WeakInductionBaseChangeTransfer → ∀ t, LocalGlobalCompatibilityInputs.Conv t → ExactInductionBaseChangeOfTwists t
def SecondStepOfLocalConstants : Prop := DeligneLocalConstants.Loc → Main → Base → CogdellPiatetskiShapiroConverseRankPred → Ops → Markers → FunSum → CondInd → Swap → WeakInductionBaseChangeTransfer → S1' → S2
def FourthStepOfLocalConstants : Prop := DeligneLocalConstants.Loc → Main → Base → RankinSelbergNice → CogdellPiatetskiShapiroConverseRankPred → Ops → Markers → Deep → FunSum → WeakInductionBaseChangeTransfer → S2 → S3 → S4l → S4
def NS4l : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → BrauerD → MackeyF → FunGam → FunSum → SmallParameterNoCommonPole → ParameterEqOfGammaFactorEq → S2 → S3 → L2c → S4l
def StrongArtinReduction : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → MonoFun → FunGam → FunSum → SmallIsoOfTraceEq → ParameterEqOfGammaFactorEq → CuspidalAlmostEverywhere → StrongArtinOfHypothesis
def MonomialFactorReduction : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → MonoFun → ParameterEqOfGammaFactorEq → MonomialFactorComparison
def ArtinDedekindReduction : Prop := DeligneLocalConstants.Loc → Main → Base → InductionHypothesisOverRat → Ops → MonoFun → StrongArtinOfHypothesis → Top.ArtinAll ∧ Top.DedekindAll
def TwistComparisonOfLocalConstants : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → MackeyF → FunGam → FunSum → ParameterEqOfGammaFactorEq → L1c
def NIndFE : Prop := DeligneLocalConstants.Loc → Lent → GammaFactorInductivity
def NSt : Prop := DeligneLocalConstants.Loc → Lent → WeilDeligneDictionary.Conductors → DeligneHenniartStability
def TensorConductorReduction : Prop := DeligneLocalConstants.Loc → Lent → WeilDeligneDictionary.Conductors → TensorConductorBound
def LEpsilonComparisonReduction : Prop := DeligneLocalConstants.Loc → LocalCorrespondence.LLC → FamilyExistenceComparison → LEpsilonFactorComparison
def RankinSelbergFunEqReduction : Prop := DeligneLocalConstants.Loc → Lent → FamilyOperationsComparison → RankinSelbergFamilyFunctionalEq
def ConverseTheoremReduction : Prop := DeligneLocalConstants.Loc → Lent → FamilyOperationsComparison → Main → Ops → ConverseTheoremLocalTwists
def NLocConv : Prop := DeligneLocalConstants.Loc → Lent → LocalCorrespondence.Checks → LocConv
def LocalConstantsOfConductors : Prop := Lent → WeilDeligneDictionary.Conductors → LocalCorrespondence.Checks → DeligneLocalConstants.Loc
def OrthogonalityReduction : Prop := Lent → FinitePlaceComparison → FamilyExistenceComparison → Orth ∧ PartialRankinSelbergContinuation
def NNearPar : Prop := Lent → FinitePlaceComparison → FamilyExistenceComparison → NearPar
def LuoRudnickSarnakOfComparison : Prop := Lent → FinitePlaceComparison → FamilyExistenceComparison → LuoRudnickSarnakExponentBound
def TemperednessOfComparison : Prop := Lent → FinitePlaceComparison → FamilyExistenceComparison → TemperedAtUnramifiedPlaces
end ArtinGalois.LocalConstantReductions
