import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.MainTheoremsReduction
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.ParameterComparison
import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistedNonvanishing.OftenGood
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.MainTheoremsDescent
import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.TensorProducts
set_option autoImplicit false
namespace ArtinGalois.EN
open ArtinGalois.Pair ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.InducedDatumApproximation ArtinGalois.E ArtinGalois.InducedConverseTheorem ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction ArtinGalois.AutomorphicParameterComparison
def DictionaryClaim : Prop := WeakTransferIffDataEq
def AdjointClaim : Prop := Adj
def NTw : Prop := InducedDatumApproximation.Tw
def HeckeFormClaim : Prop := HeckeCharacterRankOneForm
def InnerProductOfAdjoint : Prop := Adj → IsSemidefiniteInnerProduct
def StrongMultiplicityOneReduction : Prop := Orth → LuoRudnickSarnakExponentBound → Adj → VirtualStrongMultiplicityOne
def NTowers : Prop := Towers
def NMackey : Prop := Mackey
def TowerBaseChangeReduction₂ : Prop := Main → WeakTransferIffDataEq → VirtualStrongMultiplicityOne → NearPar → TowerBaseChangeInduction
def NTowAll : Prop := Main → ArthurClozelBaseChange → WeakTransferIffDataEq → VirtualStrongMultiplicityOne → NearPar → TowAll
def NTowOne : Prop := Main → WeakTransferIffDataEq → InducedDatumApproximation.Tw → NearPar → TowOne
def NMarkers : Prop := GrunwaldWangPrimeDegree → HeckeCharacterRankOneForm → Markers
def NDeep : Prop := Dens → HeckeCharacterRankOneForm → Deep
def NAdapt : Prop := Dens → Main → Base → Adapt
def NLandau : Prop := Landau
def NOrders : Prop := Orders
def NApprox : Prop := Approx
def NLimit : Prop := Limit
def NMoments : Prop := High → Low → Dom → Moments
def InducedEqOfPairZeroReduction : Prop := Main → Base → TemperedAtUnramifiedPlaces → Landau → Orders → Approx → Limit → Moments → TwistedNonvanishingTowers₂.TowerMembersOftenGood → TwistedNonvanishingTowers₂.InducedOftenGoodPrimeRank → TwistedNonvanishingTowers₂.GoodEnlarge' → InducedContinuationUnderHyp → InducedEqOfPairZeroUnderHyp
def PositiveConstituentReduction : Prop := Main → Base → Orders → InducedContinuationUnderHyp → InducedEqOfPairZeroUnderHyp → PositiveConstituentUnderHyp
def NoCommonPoleClaim : Prop := SmallParameterNoCommonPole
def SmallIsoOfTraceClaim : Prop := SmallIsoOfTraceEq
def PolesDetermineParameterClaim : Prop := PolesDetermineSmallParameter
def NFunGam : Prop := LocalCorrespondence.LLC → FunGam
def NOpsEx : Prop := LocalCorrespondence.LLC → OpsEx
def NDetInd : Prop := Main → Base → DetInd
def NOpsKeep : Prop := Main → Base → OpsEx → DetInd → OpsKeep
def NOpsProj : Prop := LocalCorrespondence.LLC → OpsProj
def ArtinOperationsReduction : Prop := Main → Base → OpsEx → ArtinFamiliesStable
def NOpsFE : Prop := LocalCorrespondence.LLC → OpsEx → FunctionalEquationOperations₂
def NMackeyF : Prop := LocalCorrespondence.LLC → MackeyF
def NDetEq : Prop := Main → Base → DetEq
def GammaQuotientReduction : Prop := Main → Base → OpsEx → LocalGammaQuotientConstant
def SmallParameterReduction : Prop := LocalCorrespondence.LLC → DeligneHenniartStability → SmallParameterNoCommonPole → PolesDetermineSmallParameter → DetEq → LocalGammaQuotientConstant → ParameterEqOfGammaFactorEq
def LocalParameterPropositionReduction : Prop := Main → Base → WeakInductionBaseChangeTransfer
def NFunSum : Prop := Main → Base → Ops → FunSum
def NExactOf : Prop := Main → Base → Ops → SmallIsoOfTraceEq → ExactOf
def NCondInd : Prop := LocalCorrespondence.LLC → OpsEx → CondInd
def NBrauerD : Prop := Main → Base → Ops → BrauerD
def NSwap0 : Prop := Main → Base → Ops → Deep → FunGam → FunSum → SmallParameterNoCommonPole → ParameterEqOfGammaFactorEq → LocalTwistFactorExchange
def TwistExchangeImplication : Prop := Main → Base → RankinSelbergNice → Ops → LocalTwistFactorExchange → Swap
def WeakInductionTwistReduction : Prop := Main → Base → Ops → FunSum → CondInd → Swap → WeakInductionBaseChangeTransfer → ∀ t, LocalGlobalCompatibilityInputs.Conv t → WeakInductionBaseChangeOfTwists t
def ExactInductionTwistReduction : Prop := Main → Base → RankinSelbergNice → Ops → Deep → CondInd → WeakInductionBaseChangeTransfer → ∀ t, LocalGlobalCompatibilityInputs.Conv t → ExactInductionBaseChangeOfTwists t
def MonomialSmallReduction : Prop := Main → Base → Ops → FunSum → MonomialSmallFunctional
def MonomialTensorReduction : Prop := Main → Base → Ops → MackeyF → MonomialTensorDual
def ArtinMonomialReduction : Prop := Main → Base → Ops → ArtinFamilyMonomial
def VirtualSumReduction : Prop := Main → Base → Ops → BrauerD → IsVirtualSumOfLayers
def CuspidalAEReduction : Prop := Main → Base → Ops → MonoFun → FunGam → FunSum → ParameterEqOfGammaFactorEq → IsVirtualSumOfLayers → CuspidalAlmostEverywhere
def StrongArtinReduction : Prop := Main → Base → Ops → MonoFun → FunGam → FunSum → SmallIsoOfTraceEq → ParameterEqOfGammaFactorEq → CuspidalAlmostEverywhere → StrongArtinOfHypothesis
def MonomialFactorReduction : Prop := Main → Base → Ops → MonoFun → ParameterEqOfGammaFactorEq → MonomialFactorComparison
def BaseHypothesisReduction : Prop := Main → Base → Top.W → InductionHypothesisOverRat
def NIndChar : Prop := Main → Base → InductionHypothesisOverRat → Ops → MonoFun → FunGam → FunSum → SmallIsoOfTraceEq → ParameterEqOfGammaFactorEq → StrongArtinOfHypothesis → MonomialFactorComparison → IndChar
def ArtinDedekindReduction : Prop := Main → Base → InductionHypothesisOverRat → Ops → MonoFun → StrongArtinOfHypothesis → Top.ArtinAll ∧ Top.DedekindAll
def AuxiliaryLemmaReduction : Prop := Main → Base → Ops → FunGam → FunSum → ParameterEqOfGammaFactorEq → L2c
def InductionLemmaReduction : Prop := Main → Base → Ops → MackeyF → FunGam → FunSum → ParameterEqOfGammaFactorEq → IndChar → L2c → InducibleCompositumStep
def CharacterTwistVirtualSumReduction : Prop := Main → Base → CharacterTwistVirtualSum
def UnramifiedConstituentsReduction : Prop := Main → Base → Ops → MackeyF → Adapt → InducibleCompositumStep → UnramifiedConstituentsMatch
def RestrictedInductionSumReduction : Prop := Main → Base → Ops → CharacterTwistVirtualSum → UnramifiedConstituentsMatch → RestrictedInductionAutomorphic
def BaseChangeFibresReduction : Prop := Main → Base → Ops → UnramifiedConstituentsMatch → RestrictedInductionAutomorphic → BaseChangeFibresFinite
def WeakInductionExistsReduction : Prop := Main → Base → Ops → UnramifiedConstituentsMatch → RestrictedInductionAutomorphic → BaseChangeFibresFinite → WeakInductionExists
def WeakInductionTowerReduction : Prop := Main → Base → Top.W → TowAll → WeakInductionBaseChangeOfTwists (fun n => n - 1) → WeakInductionExists → InducibleRelativeStep
def InducibleStrongArtinReduction : Prop := Main → Base → Top.W → Ops → MonoFun → FunGam → FunSum → ParameterEqOfGammaFactorEq → ExactOf → ExactInductionBaseChangeOfTwists (fun n => n - 1) → StrongArtinOfHypothesis → MonomialFactorComparison → InducibleRelativeStep → InducibleStrongArtinBaseChange
def FirstStepReduction : Prop := Main → Base → S1
def NS1p : Prop := Main → Base → S1 → S1'
def SecondStepReduction : Prop := Main → Base → CogdellPiatetskiShapiroConverseRankPred → Ops → Markers → FunSum → CondInd → Swap → WeakInductionBaseChangeTransfer → S1' → S2
def ThirdStepReduction : Prop := Main → Base → Ops → Markers → FunGam → FunSum → SmallIsoOfTraceEq → ParameterEqOfGammaFactorEq → S1 → S2 → BrauerD → S3
def NS4l : Prop := Main → Base → Ops → BrauerD → MackeyF → FunGam → FunSum → SmallParameterNoCommonPole → ParameterEqOfGammaFactorEq → S2 → S3 → L2c → S4l
def FourthStepReduction : Prop := Main → Base → RankinSelbergNice → CogdellPiatetskiShapiroConverseRankPred → Ops → Markers → Deep → FunSum → WeakInductionBaseChangeTransfer → S2 → S3 → S4l → S4
def TowerInducibilityOfConstituents : Prop := InducedEqOfPairZeroUnderHyp → PositiveConstituentUnderHyp → S4 → FieldTowers.A01'
def UnramifiedParameterMatchReduction : Prop := Main → Base → Ops → FunGam → FunSum → ParameterEqOfGammaFactorEq → UnramifiedParameterMatch
def SingleFormBaseChangeReduction : Prop := Main → Base → Ops → UnramifiedParameterMatch → FieldTowers.A01' → SingleFormBaseChange
def InduciblePrimeRankReduction : Prop := TowAll → SingleFormBaseChange → FieldTowers.InducibleOfHypothesisPrimeRank
def TensorProductCMReduction : Prop := SolubleTowers.TensorAll → WeakTensorProductExistsCM
def NChars : Prop := Main → Base → Markers → Chars
def NCharInd : Prop := Main → Base → Chars → CharInd
def NCore : Prop := Main → Base → Chars → CharInd → Core
def TowerInducibilityOfTensorProduct : Prop := WeakTensorProductExistsCM → Core → InducedEqOfPairZeroUnderHyp → PositiveConstituentUnderHyp → FieldTowers.A01'
def WeilStrongArtinReduction : Prop := Main → Base → WeilDec → Ops → MonoFun → FunGam → FunSum → SmallIsoOfTraceEq → ParameterEqOfGammaFactorEq → StrongArtinOfHypothesis → MonomialFactorComparison → CuspidalAlmostEverywhere → StrongArtinWeilGroup
def WeilHolomorphyReduction : Prop := Main → Base → CogdellPiatetskiShapiroConverse₂ → WeilDec → Top.W → Ops → MonoFun → StrongArtinWeilGroup → RankinSelbergNice → ArtinHolomorphyWeilGroup
def StrongArtinDimThreeReduction : Prop := Main → Base → MonoFun → ArtinHolomorphyWeilGroup → StrongArtinDimThree
def StrongArtinInductionReduction : Prop := Main → Base → Top.W → Ops → InducibleRelativeStep → StrongArtinWeilGroup → ExactInductionBaseChangeOfTwists (fun n => max 1 (n - 2)) → MonoFun → InducibleBaseInductionConclusion
def FinitePlaceComparisonReduction : Prop := Lent → FinitePlaceComparison
def FamilyExistenceComparisonClaim : Prop := FamilyExistenceComparison
def LEpsilonComparisonReduction : Prop := LocalCorrespondence.LLC → FamilyExistenceComparison → LEpsilonFactorComparison
def InductionComparisonReduction : Prop := LocalCorrespondence.LLC → InductionRestrictionComparison
def OrthogonalityImplication : Prop := Lent → Orth ∧ PartialRankinSelbergContinuation
def NComp : Prop := Lent → FamilyExistenceComparison → Comp
def NCompTw : Prop := Lent → FamilyExistenceComparison → CompTw ∧ CompOne
def NSmall : Prop := Lent → FamilyExistenceComparison → SmallSum
def RankinSelbergFunEqReduction : Prop := Lent → FamilyOperationsComparison → RankinSelbergFamilyFunctionalEq
def RankinSelbergReduction₂ : Prop := Lent → FamilyOperationsComparison → Strip → RankinSelbergNice
def NIndFE : Prop := Lent → GammaFactorInductivity
def NSt : Prop := Lent → DeligneHenniartStability
def CharacterExtensionClaim : Prop := IdeleClassCharacterExtension
def DensityOfCharacterExtension : Prop := IdeleClassCharacterExtension → Dens
def GrunwaldWangClaim : Prop := GrunwaldWangPrimeDegree
def NBrauer : Prop := Brauer
def ClassFieldTheoryReduction : Prop := Lent → FamilyExistenceComparison → GlobalClassFieldTheory₂
def GlobalizationOfBrauer : Prop := Lent → Brauer → GlobalClassFieldTheory₂ → IdeleClassCharacterExtension → FamilyExistenceComparison → Glob
def NLocConv : Prop := Lent → LocConv
def ArthurClozelReduction : Prop := Lent → Strip → ArthurClozelBaseChange
def NCycAdm : Prop := Lent → FamilyOperationsComparison → CycAdm
def NSplitEx : Prop := Lent → FamilyOperationsComparison → SplitEx
def TemperednessReduction : Prop := Lent → TemperedAtUnramifiedPlaces
def StrongArtinTransferReduction : Prop := Lent → FamilyOperationsComparison → StrongArtinTransfer
def InductionBaseChangeTransferReduction : Prop := Lent → FamilyOperationsComparison → InductionBaseChangeTransfer
def NHeadE : Prop := Lent → StrongArtinTransfer → InductionBaseChangeTransfer → Top.W → InducibleStrongArtinBaseChange → (Top.ArtinAll ∧ Top.DedekindAll) → TopX.Head
def NE1X : Prop := Lent → FamilyOperationsComparison → StrongArtinTransfer → InductionBaseChangeTransfer → InducibleStrongArtinBaseChange → InducibleBaseInductionConclusion → StrongArtinDimThree → (Top.ArtinAll ∧ Top.DedekindAll) → Par.AllL fun _ _ r => TopX.StrongArtinInductionBaseChangeInducible r ∧ TopX.ArtinDedekindStrongArtinRankLeThree r
def LuoRudnickSarnakReduction : Prop := Lent → LuoRudnickSarnakExponentBound
def TensorConductorReduction : Prop := Lent → WeilDeligneDictionary.Conductors → TensorConductorBound
def NNearPar : Prop := Lent → NearPar
def NOne : Prop := Lent → FamilyOperationsComparison → One
def NormCharacterReduction : Prop := Lent → FamilyOperationsComparison → NormChar
def TwistComparisonImplication : Prop := Main → Base → Ops → MackeyF → FunGam → FunSum → ParameterEqOfGammaFactorEq → L1c
def NCondInd2 : Prop := LocalCorrespondence.LLC → OpsEx → CondInd2
def InducibleBaseChangeImplication : Prop := Main → Base → Ops → FunSum → ConverseTheoremLocalTwists → RamanujanRealPlaceRational → L1c → CondInd2 → LocalTwistFactorExchange → WeakInductionBaseChangeTransfer → InducibleGaloisBaseChange
def GaloisInducibilityImplication : Prop := Base → SingleFormBaseChange → BEnd.TheoremB0_3' → GaloisInducibilityHypothesis
def BaseHypothesisOfGaloisHypothesis : Prop := Main → Base → GaloisInducibilityHypothesis → InductionHypothesisOverRat
def StrongArtinGaloisReduction : Prop := Main → Base → Ops → MonoFun → FunGam → FunSum → ParameterEqOfGammaFactorEq → ExactOf → StrongArtinOfHypothesis → MonomialFactorComparison → RestrictedInductionAutomorphic → WeakInductionExists → GaloisInducibilityHypothesis → InducibleGaloisBaseChange → StrongArtinBaseChangeGalois
def RamanujanRationalImplication : Prop := Lent → FamilyExistenceComparison → RamanujanRealPlaceRational
def ConverseTheoremReduction : Prop := Lent → FamilyOperationsComparison → Main → Ops → ConverseTheoremLocalTwists
def NHeadG : Prop := Lent → StrongArtinTransfer → InductionBaseChangeTransfer → StrongArtinBaseChangeGalois → (Top.ArtinAll ∧ Top.DedekindAll) → TopX.Head
end ArtinGalois.EN
