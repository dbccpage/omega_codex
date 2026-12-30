import Gln.ArtinConjecture.GaloisFields.Statements.RelativeTraceFormula.WeylIntegration
import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.DeligneLocalConstants
import Gln.ArtinConjecture.GaloisFields.Assembly.PrimeRankTowers.SatakeShape
import Gln.Functoriality.Statements.Statements.LocalLanglands.Conductors
set_option autoImplicit false
namespace ArtinGalois.BaseChangeLemmaOfInputs
open ArtinGalois.AsaiFamilyMasses ArtinGalois.PW
def FamilySystemOfTrivialForm : Prop := ArtinGalois.LocalGlobalCompatibilityInputs.One → FamilySystemReduction
def FunEqOfConductors : Prop := ArtinGalois.DeligneLocalConstants.Loc → WeilDeligneDictionary.Conductors → MemShape → TwistedFunctionalEquationReduction
def FWt : Prop := ArtinGalois.DeligneLocalConstants.Loc → WeilDeligneDictionary.Conductors → MemShape → FamilyFunctionalEquation₃ → UniformEpsilonGammaBound → NWt
def GlobalEpsilonOfLocalConstants : Prop := ArtinGalois.DeligneLocalConstants.Loc → WeilDeligneDictionary.Conductors → GlobalEpsilonOfConductorFormula
def FSpecN : Prop := MemShape → NSpecN
def FSysEx : Prop := WeylSU → WeylIntegrationSymplectic → MemShape → NSysEx
def FNe : Prop := WeilDeligneDictionary.Conductors → NNe
def FFamCount : Prop := WeilDeligneDictionary.Conductors → ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.LocalGlobalCompatibilityInputs.HeckeCharacterRankOneForm → ArtinGalois.LocalGlobalCompatibilityInputs.CompOne → NFamCount
def FWtE : Prop := WeylSU → WeylIntegrationSymplectic → MemShape → NWtE
def FamilyCountAuxOfWeylIntegration : Prop := WeylSU → WeylIntegrationSymplectic → MemShape → FamilyCountAuxiliaryClaim
end ArtinGalois.BaseChangeLemmaOfInputs
