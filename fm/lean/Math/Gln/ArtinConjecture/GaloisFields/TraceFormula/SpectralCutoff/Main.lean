import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralCutoff.Reduction
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralCutoff.Cutoff
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralCutoff.Finiteness
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralCutoff.ExceptionalSetDensity
import Gln.ArtinConjecture.GaloisFields.LFunctions.QuotientEstimates.MeanValue
import Gln.ArtinConjecture.GaloisFields.LFunctions.QuotientEstimates.Continuity
import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalForms.Part29
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.Fz.j_holds : ArtinGalois.AutomorphicHeckeAnalysis.Fz.J := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Fz.J
  exact fun pS pC => ArtinGaloisProofs.a12_fin5z.nFin5Z_of pC pS

theorem ArtinGalois.AutomorphicHeckeAnalysis.Fz.spectral_cutoff_holds : ArtinGalois.AutomorphicHeckeAnalysis.Fz.PartsDef40 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Fz.PartsDef40
  exact ArtinGaloisProofs.a12_fin5z.pCut_of ArtinGaloisProofs.a12_fin5z.qBad ArtinGalois.AutomorphicHeckeAnalysis.QuotientContinuityMean.qMean_holds ArtinGalois.AutomorphicHeckeAnalysis.QuotientContinuityMean.qCont_holds ArtinGaloisProofs.a12_fin5z.qFin

theorem ArtinGalois.AutomorphicHeckeAnalysis.Fz.paleyWienerStatement_holds : ArtinGalois.AutomorphicHeckeAnalysis.Fz.PaleyWienerTowerBounds := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Fz.PaleyWienerTowerBounds
  exact ArtinGaloisProofs.a12_fin5z.pW
