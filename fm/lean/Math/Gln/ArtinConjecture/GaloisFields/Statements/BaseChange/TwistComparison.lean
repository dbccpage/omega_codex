import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.MainTheoremsReduction
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.ParameterComparison
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.MainTheoremsDescent
import Gln.ArtinConjecture.GaloisFields.Statements.MainTheorems.Implications
set_option autoImplicit false
namespace ArtinGalois.GaloisBaseChangeReductions
open ArtinGalois.Pair ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.InducedDatumApproximation ArtinGalois.E ArtinGalois.InducedConverseTheorem ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction ArtinGalois.AutomorphicParameterComparison
def NSwap0 : Prop := Main → Base → Ops → Deep → FunGam → FunSum → SmallParameterNoCommonPole → ParameterEqOfGammaFactorEq → LocalTwistFactorExchange
def TwistExchangeReduction : Prop := Main → Base → RankinSelbergNice → Ops → LocalTwistFactorExchange → Swap
def TwistComparisonReduction : Prop := Main → Base → Ops → MackeyF → FunGam → FunSum → ParameterEqOfGammaFactorEq → L1c
def NCondInd2 : Prop := LocalCorrespondence.LLC → OpsEx → CondInd2
def InducibleBaseChangeReduction : Prop := Main → Base → Ops → FunSum → ConverseTheoremLocalTwists → RamanujanRealPlaceRational → L1c → CondInd2 → LocalTwistFactorExchange → WeakInductionBaseChangeTransfer → InducibleGaloisBaseChange
def GaloisInducibilityReduction : Prop := Base → SingleFormBaseChange → BEnd.TheoremB0_3' → GaloisInducibilityHypothesis
def BaseHypothesisOfGaloisHypothesis : Prop := Main → Base → GaloisInducibilityHypothesis → InductionHypothesisOverRat
def StrongArtinGaloisReduction : Prop := Main → Base → Ops → MonoFun → FunGam → FunSum → ParameterEqOfGammaFactorEq → ExactOf → StrongArtinOfHypothesis → MonomialFactorComparison → RestrictedInductionAutomorphic → WeakInductionExists → GaloisInducibilityHypothesis → InducibleGaloisBaseChange → StrongArtinBaseChangeGalois
def RamanujanRationalReduction : Prop := Lent → FamilyExistenceComparison → RamanujanRealPlaceRational
def ConverseTheoremReduction : Prop := Lent → FamilyOperationsComparison → Main → Ops → ConverseTheoremLocalTwists
def MainTheoremOfGaloisCase : Prop := Lent → Main → Ops → TopJ.EmbeddingInAlgebraicClosure → StrongArtinTransfer → InductionBaseChangeTransfer → StrongArtinBaseChangeGalois → (Top.ArtinAll ∧ Top.DedekindAll) → TopX.MainTheoremsAbstractFields
def NHeadG : Prop := Lent → StrongArtinTransfer → InductionBaseChangeTransfer → StrongArtinBaseChangeGalois → (Top.ArtinAll ∧ Top.DedekindAll) → TopX.Head
end ArtinGalois.GaloisBaseChangeReductions
