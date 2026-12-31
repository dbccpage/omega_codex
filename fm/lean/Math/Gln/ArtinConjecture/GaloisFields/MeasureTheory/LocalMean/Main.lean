import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalMeanBound.Assembly
import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalMeanBound.DataAsRoots
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.Lc.j_holds : ArtinGalois.AutomorphicHeckeAnalysis.Lc.J := fun hC =>
  ArtinGaloisProofs.LocalTraceVariables.localFactor_assembly hC ArtinGaloisProofs.LocalTraceVariables.local_data_as_roots
