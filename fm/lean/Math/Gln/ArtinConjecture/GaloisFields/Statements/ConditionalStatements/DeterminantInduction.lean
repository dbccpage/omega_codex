import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.InducedCharacterStatements
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.InducedDeterminant
set_option autoImplicit false
namespace ArtinGalois.ConditionalReductions
def NDetInd : Prop := ArtinGalois.InducedDeterminant.DetOne → ArtinGalois.InducedDeterminant.DetRk1 → ArtinGalois.InducedDeterminant.DetGrp → ArtinGalois.InducedDeterminant.IndSplit → ArtinGalois.LocalConstantInductionReductions.NDetInd
end ArtinGalois.ConditionalReductions
