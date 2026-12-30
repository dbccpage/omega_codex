import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.SpectralMass
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.FiniteCentralCharacter
set_option autoImplicit false
namespace ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
open ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AsaiFamilyMasses
def MassIdentityOfAsaiPositivity : Prop := AsPos → FiniteCentralCharacterProperty → CenInf → ConjStd → SatakeBoundAndDual → MassId
def AsaiPositivityOfCentralCharacter : Prop := ArtinGalois.PW.MemShape → ArtinGalois.BaseChangeIntermediate.NearPar → SpanLoc → FiniteCentralCharacterProperty → CenInf → ConjStd → SatakeBoundAndDual → AsaiSignTwistExists → L1D → AsPos
def XLift2 : Prop := ArtinGalois.PW.MemShape → ArtinGalois.BaseChangeIntermediate.NearPar → SpanLoc → EllPar → SphericalCuspFormTranslate → IsArtinConductorExponent → WeilDeligneDictionary.Conductors → Lift
end ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
