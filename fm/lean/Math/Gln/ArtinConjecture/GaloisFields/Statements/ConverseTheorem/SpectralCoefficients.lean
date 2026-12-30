import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.TestPolynomial
import Gln.ArtinConjecture.GaloisFields.Statements.RelativeTraceFormula.WeylIntegration
set_option autoImplicit false
namespace ArtinGalois.AutomorphicHeckeAnalysis
def SpectralLimitOfLengthBound : Prop := ArtinGalois.BaseChangeLemmaOfInputs.MeanOne → ArtinGalois.SliceCentralCharacter.Coef → TestPolynomialLengthBound → TestPolynomialSpectralLimit
def TestPolynomialLengthInput : Prop := TestPolynomialLengthBound
end ArtinGalois.AutomorphicHeckeAnalysis
