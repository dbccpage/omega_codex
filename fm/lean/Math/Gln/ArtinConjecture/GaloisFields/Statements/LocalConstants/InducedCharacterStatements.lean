import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.MainTheoremsReduction
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.ParameterComparison
import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.DeligneLocalConstants
set_option autoImplicit false
namespace ArtinGalois.LocalConstantInductionReductions
open ArtinGalois.Pair ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.InducedDatumApproximation ArtinGalois.E ArtinGalois.InducedConverseTheorem ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction ArtinGalois.AutomorphicParameterComparison
def InductionLemmaOfLocalConstants : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → MackeyF → FunGam → FunSum → ParameterEqOfGammaFactorEq → IndChar → L2c → InducibleCompositumStep
def AuxiliaryLemmaOfLocalConstants : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → FunGam → FunSum → ParameterEqOfGammaFactorEq → L2c
def NIndChar : Prop := DeligneLocalConstants.Loc → Main → Base → InductionHypothesisOverRat → Ops → MonoFun → FunGam → FunSum → SmallIsoOfTraceEq → ParameterEqOfGammaFactorEq → StrongArtinOfHypothesis → MonomialFactorComparison → IndChar
def UnramifiedConstituentsOfLocalConstants : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → MackeyF → Adapt → InducibleCompositumStep → UnramifiedConstituentsMatch
def RestrictedInductionSumReduction : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → CharacterTwistVirtualSum → UnramifiedConstituentsMatch → RestrictedInductionAutomorphic
def BaseChangeFibresReduction : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → UnramifiedConstituentsMatch → RestrictedInductionAutomorphic → BaseChangeFibresFinite
def WeakInductionExistsReduction : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → UnramifiedConstituentsMatch → RestrictedInductionAutomorphic → BaseChangeFibresFinite → WeakInductionExists
def ThirdStepOfLocalConstants : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → Markers → FunGam → FunSum → SmallIsoOfTraceEq → ParameterEqOfGammaFactorEq → S1 → S2 → BrauerD → S3
def ParameterMatchOfLocalConstants : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → FunGam → FunSum → ParameterEqOfGammaFactorEq → UnramifiedParameterMatch
def CuspidalAEReduction : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → MonoFun → FunGam → FunSum → ParameterEqOfGammaFactorEq → IsVirtualSumOfLayers → CuspidalAlmostEverywhere
def StrongArtinGaloisReduction : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → MonoFun → FunGam → FunSum → ParameterEqOfGammaFactorEq → ExactOf → StrongArtinOfHypothesis → MonomialFactorComparison → RestrictedInductionAutomorphic → WeakInductionExists → GaloisInducibilityHypothesis → InducibleGaloisBaseChange → StrongArtinBaseChangeGalois
def InducibleStrongArtinReduction : Prop := DeligneLocalConstants.Loc → Main → Base → Top.W → Ops → MonoFun → FunGam → FunSum → ParameterEqOfGammaFactorEq → ExactOf → ExactInductionBaseChangeOfTwists (fun n => n - 1) → StrongArtinOfHypothesis → MonomialFactorComparison → InducibleRelativeStep → InducibleStrongArtinBaseChange
def WeilStrongArtinReduction : Prop := DeligneLocalConstants.Loc → Main → Base → WeilDec → Ops → MonoFun → FunGam → FunSum → SmallIsoOfTraceEq → ParameterEqOfGammaFactorEq → StrongArtinOfHypothesis → MonomialFactorComparison → CuspidalAlmostEverywhere → StrongArtinWeilGroup
def WeilHolomorphyReduction : Prop := DeligneLocalConstants.Loc → Main → Base → CogdellPiatetskiShapiroConverse₂ → WeilDec → Top.W → Ops → MonoFun → StrongArtinWeilGroup → RankinSelbergNice → ArtinHolomorphyWeilGroup
def StrongArtinInductionReduction : Prop := DeligneLocalConstants.Loc → Main → Base → Top.W → Ops → InducibleRelativeStep → StrongArtinWeilGroup → ExactInductionBaseChangeOfTwists (fun n => max 1 (n - 2)) → MonoFun → InducibleBaseInductionConclusion
def SingleFormBaseChangeReduction : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → UnramifiedParameterMatch → FieldTowers.A01' → SingleFormBaseChange
def TwistExchangeOfLocalConstants : Prop := DeligneLocalConstants.Loc → Main → Base → RankinSelbergNice → Ops → LocalTwistFactorExchange → Swap
def NSmall : Prop := DeligneLocalConstants.Loc → Lent → FamilyExistenceComparison → SmallSum
def NSplitEx : Prop := DeligneLocalConstants.Loc → Lent → FamilyOperationsComparison → SplitEx
def NComp : Prop := DeligneLocalConstants.Loc → Lent → FamilyExistenceComparison → Comp
def NCompTw : Prop := DeligneLocalConstants.Loc → Lent → FamilyExistenceComparison → CompTw ∧ CompOne
def NDetInd : Prop := DeligneLocalConstants.Loc → Main → Base → DetInd
def NormCharacterOfLocalConstants : Prop := DeligneLocalConstants.Loc → Lent → FamilyOperationsComparison → NormChar
def NOne : Prop := DeligneLocalConstants.Loc → Lent → FamilyOperationsComparison → One
def ClassFieldTheoryOfLocalConstants : Prop := DeligneLocalConstants.Loc → Lent → FamilyExistenceComparison → GlobalClassFieldTheory₂
def GlobalizationOfLocalConstants : Prop := DeligneLocalConstants.Loc → Lent → Brauer → GlobalClassFieldTheory₂ → IdeleClassCharacterExtension → FamilyExistenceComparison → Glob
end ArtinGalois.LocalConstantInductionReductions
