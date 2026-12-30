import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.TwistComparison
import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.NodesWithLocalConstants
import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.InducedCharacterStatements
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.WeilRepresentations
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.LocalLanglandsHypotheses
set_option autoImplicit false
namespace ArtinGalois.ComparisonReductions
def FinitePlaceComparisonOfLocalGlobal : Prop := LocalGlobalInputs.Lent2 → ArtinGalois.EN.FinitePlaceComparisonReduction
def NNearPar : Prop := LocalGlobalInputs.Lent2 → ArtinGalois.LocalConstantReductions.NNearPar
def OrthogonalityOfLocalGlobal : Prop := LocalGlobalInputs.Lent2 → ArtinGalois.LocalConstantReductions.OrthogonalityReduction
def LuoRudnickSarnakOfLocalGlobal : Prop := LocalGlobalInputs.Lent2 → ArtinGalois.LocalConstantReductions.LuoRudnickSarnakOfComparison
def TemperednessOfLocalGlobal : Prop := LocalGlobalInputs.Lent2 → ArtinGalois.LocalConstantReductions.TemperednessOfComparison
def NComp : Prop := LocalGlobalInputs.Lent2 → ArtinGalois.LocalConstantInductionReductions.NComp
def NCompTw : Prop := LocalGlobalInputs.Lent2 → ArtinGalois.LocalConstantInductionReductions.NCompTw
def NSmall : Prop := LocalGlobalInputs.Lent2 → ArtinGalois.LocalConstantInductionReductions.NSmall
def NSplitEx : Prop := LocalGlobalInputs.Lent2 → ArtinGalois.LocalConstantInductionReductions.NSplitEx
def NSt : Prop := LocalGlobalInputs.Lent2 → ArtinGalois.LocalConstantReductions.NSt
def TensorConductorReduction : Prop := LocalGlobalInputs.Lent2 → ArtinGalois.LocalConstantReductions.TensorConductorReduction
def ClassFieldTheoryOfLocalGlobal : Prop := LocalGlobalInputs.Lent2 → ArtinGalois.LocalConstantInductionReductions.ClassFieldTheoryOfLocalConstants
def GlobalizationOfLocalGlobal : Prop := LocalGlobalInputs.Lent2 → ArtinGalois.LocalConstantInductionReductions.GlobalizationOfLocalConstants
def NLocConv : Prop := LocalGlobalInputs.Lent2 → ArtinGalois.LocalConstantReductions.NLocConv
def NCycAdm : Prop := LocalGlobalInputs.Lent2 → ArtinGalois.EN.NCycAdm
def NOne : Prop := LocalGlobalInputs.Lent2 → ArtinGalois.LocalConstantInductionReductions.NOne
def NormCharacterOfLocalGlobal : Prop := LocalGlobalInputs.Lent2 → ArtinGalois.LocalConstantInductionReductions.NormCharacterOfLocalConstants
def LocalConstantsOfLocalGlobal : Prop := LocalGlobalInputs.Lent2 → ArtinGalois.LocalConstantReductions.LocalConstantsOfConductors
def ConverseTheoremReduction : Prop := LocalGlobalInputs.Lent2 → ArtinGalois.LocalConstantReductions.ConverseTheoremReduction
def RamanujanRationalOfLocalGlobal : Prop := LocalGlobalInputs.Lent2 → ArtinGalois.GaloisBaseChangeReductions.RamanujanRationalReduction
def RankinSelbergFunEqReduction : Prop := LocalGlobalInputs.Lent2 → ArtinGalois.LocalConstantReductions.RankinSelbergFunEqReduction
def StrongArtinTransferOfLocalGlobal : Prop := LocalGlobalInputs.Lent2 → ArtinGalois.EN.StrongArtinTransferReduction
def InductionTransferOfLocalGlobal : Prop := LocalGlobalInputs.Lent2 → ArtinGalois.EN.InductionBaseChangeTransferReduction
def NIndFE : Prop := LocalGlobalInputs.Lent2 → E.OpsEx → E.FunctionalEquationOperations₂ → E.OpsProj → AutomorphicParameterComparison.FamilyOperationsComparison → EL.WDc → ArtinGalois.LocalConstantReductions.NIndFE
def ArthurClozelOfLocalGlobal : Prop := LocalGlobalInputs.Lent2 → ArtinGalois.EN.ArthurClozelReduction
def RankinSelbergOfLocalGlobal : Prop := LocalGlobalInputs.Lent2 → ArtinGalois.EN.RankinSelbergReduction₂
def LEpsilonComparisonReduction : Prop := LocalGlobalInputs.Lent2 → ArtinGalois.LocalConstantReductions.LEpsilonComparisonReduction
def FamilyExistenceOfLocalGlobal : Prop := LocalGlobalInputs.Lent2 → ArtinGalois.EN.FamilyExistenceComparisonClaim
end ArtinGalois.ComparisonReductions
