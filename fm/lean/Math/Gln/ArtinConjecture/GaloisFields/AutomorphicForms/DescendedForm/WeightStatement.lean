import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescendedForm.Statement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.Statement
set_option autoImplicit false
namespace ArtinGalois.Fam.DescentsToralLevelZero
open ArtinGalois.Fam.CuspidalInduction
def DescentWeightReduction : Prop := CompositumCyclicOfDegreeP → PHk → NotInvariantOfWeights → CuspidalInduction.InducedFormUnramifiedAwayFromP → DescentWeightOfCharacterWeights
def DescentLocalPropertiesReduction : Prop := CompositumCyclicOfDegreeP → PHk → NotInvariantOfWeights → CuspidalInduction.InducedFormUnramifiedAwayFromP → DescentLocalPropertiesOfWeights
end ArtinGalois.Fam.DescentsToralLevelZero
