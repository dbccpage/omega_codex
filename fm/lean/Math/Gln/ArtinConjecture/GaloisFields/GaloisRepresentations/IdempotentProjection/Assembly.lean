import Gln.ArtinConjecture.GaloisFields.Statements.Germs.Projector
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.IdempotentProjection.ProjectionFromBasis
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ArtinGalois.FrobeniusProjector

theorem projAsm_holds : ArtinGalois.FrobeniusProjector.ProjAsm := by
  unfold ArtinGalois.FrobeniusProjector.ProjAsm
  intro hB
  exact ArtinGaloisProofs.NewtonIdempotentProjection.proj_of_B hB

end ArtinGalois.FrobeniusProjector
