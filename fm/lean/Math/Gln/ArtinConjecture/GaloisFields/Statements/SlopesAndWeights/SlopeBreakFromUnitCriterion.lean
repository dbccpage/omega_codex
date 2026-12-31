import Gln.ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.PositiveWeight
set_option autoImplicit false
open ArtinGalois.Loc ArtinGalois.Data ArtinGalois.BMid
namespace ArtinGalois.AutomorphyLiftingGlobalData
def SlopeBreakOfCharacterSumsConnected : Prop := PotentialDiagonalisability₂ → ApproxFacts → LemmaB5_2 → ArtinGalois.BNodes4.CharacterSumsConnectedPos → SlopesRes → PropB5_3
end ArtinGalois.AutomorphyLiftingGlobalData
