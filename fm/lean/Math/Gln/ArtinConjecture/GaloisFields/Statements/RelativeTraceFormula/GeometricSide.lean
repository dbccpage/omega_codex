import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.FamilyCount
import Gln.ArtinConjecture.GaloisFields.Assembly.PrimeRankTowers.SatakeShape
set_option autoImplicit false
namespace ArtinGalois.BaseChangeLemmaOfInputs
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal
def GeometricSideOfMomentBounds : Prop := ArtinGalois.PW.PlAx → ArtinGalois.PW.CompactGroupMomentBounds → SatakeBoundAndDual → GeometricSideAssembly₂
def DShape : Prop := Tree → EllipticParameterPrimeRank → ArtinGalois.EllipticPrimeRank.E1 → ArtinGalois.PW.MemShape
end ArtinGalois.BaseChangeLemmaOfInputs
