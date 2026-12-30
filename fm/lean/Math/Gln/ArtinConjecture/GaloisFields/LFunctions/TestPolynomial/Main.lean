import Gln.ArtinConjecture.GaloisFields.LFunctions.TestPolynomial.Assembly
import Gln.ArtinConjecture.GaloisFields.LFunctions.TestPolynomial.HighRankTerms
import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.SpectralCoefficients
set_option autoImplicit false
set_option linter.unusedVariables false

theorem ArtinGalois.AutomorphicHeckeAnalysis.testPolynomialEstimateOfParts_holds : ArtinGalois.AutomorphicHeckeAnalysis.TestPolynomialEstimateOfParts := fun h1 h2 h3 h4 =>
  ArtinGaloisProofs.a12_s12.assemble ArtinGaloisProofs.a12_s12.testPolynomial_mem ArtinGaloisProofs.a12_s12.highRank_bound h1 h2 h3 h4

theorem ArtinGalois.AutomorphicHeckeAnalysis.xMem_holds : ArtinGalois.AutomorphicHeckeAnalysis.TestPolynomialLengthInput := ArtinGaloisProofs.a12_s12.testPolynomial_mem
