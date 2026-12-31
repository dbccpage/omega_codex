import Gln.ArtinConjecture.GaloisFields.Statements.Slices.UniformOrderCentralCharacter
import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.OrbitSum
set_option autoImplicit false
namespace ArtinGalois.AutomorphicHeckeAnalysis.Orb2
open ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.SliceCentralCharacter
def J2 : Prop := SysCen → Conv → RankOrbitContribution → Loc → Bad → ArtinGalois.BaseChangeLemmaOfInputs.OrbitSumOfRelevantOrbits
def YRk : Prop := SysCen → Conv → RankOrbitContribution
def BadOrbitsOfCentralCharacter : Prop := SysCen → Conv → Bad
def LocalOrbitsOfWeylIntegration : Prop := ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → Conv → Loc
end ArtinGalois.AutomorphicHeckeAnalysis.Orb2
