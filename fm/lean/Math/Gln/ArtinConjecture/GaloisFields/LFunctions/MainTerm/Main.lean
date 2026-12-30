import Gln.ArtinConjecture.GaloisFields.LFunctions.MainTerm.Assembly
import Gln.ArtinConjecture.GaloisFields.LFunctions.MainTerm.IntegrandBounded
import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.ResidueExpansion
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.Pl.jMain_holds : ArtinGalois.AutomorphicHeckeAnalysis.Pl.JMain := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Pl.JMain
  exact fun hm he => ArtinGaloisProofs.MatchedResidueSum.pMain_of' hm he ArtinGaloisProofs.MatchedResidueSum.leftSideIntegrable_holds
