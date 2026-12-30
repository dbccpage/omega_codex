import Gln.ArtinConjecture.GaloisFields.Assembly.Reciprocity.Models
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystemTheorems
set_option autoImplicit false
namespace ArtinGalois.ReciprocityTheoremAssembly
open ArtinSoluble.Main
def H_Five : Prop := FIn → SIn → FA.TwistedTraceHypothesesSpecialPrime → FA.TwistedTraceLemmaSpecialPrime → TopFive
def ReciprocityFromMeasures : Prop := FIn → SelmerAssemblyInputs → FA.TwistedTraceHypothesesSpecialPrime → FA.TwistedTraceLemmaSpecialPrime → M_theta → M_sys → M_mc → KatzMeasureBaseChange → KatzMeasureCyclicExtension → FamilyModelsExist
end ArtinGalois.ReciprocityTheoremAssembly
