import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitalFactorisation.GeneralFactorisation
import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitalFactorisation.AdelicFactorisation
set_option autoImplicit false
open NumberField
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.Fg.yFg2_holds : ArtinGalois.AutomorphicHeckeAnalysis.Fg.FactorisationOfSupport := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Fg.FactorisationOfSupport
  exact ArtinGaloisProofs.LocalOrbitalIntegrals.factGen_of

theorem ArtinGalois.AutomorphicHeckeAnalysis.Fg.yLoc_holds : ArtinGalois.AutomorphicHeckeAnalysis.Fg.LocalOrbitsOfFactorisation := ArtinGaloisProofs.LocalOrbitalIntegrals.yLoc

theorem ArtinGalois.AutomorphicHeckeAnalysis.Fg.yConj_holds : ArtinGalois.AutomorphicHeckeAnalysis.Fg.LocalConjugationClaim := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Fg.LocalConjugationClaim
  exact ArtinGaloisProofs.LocalOrbitalIntegrals.conjLoc
