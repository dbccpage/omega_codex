import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.TorusProjection
import Gln.ArtinConjecture.GaloisFields.RealGroups.TorusProjection.DiagonalTorus
set_option autoImplicit false
namespace ArtinGalois.HarmonicFormComparison
theorem torProjC_holds : ArtinGalois.HarmonicFormComparison.TorProjC := by
  unfold ArtinGalois.HarmonicFormComparison.TorProjC
  intro K _ _ N w0 k
  exact ArtinGaloisProofs.IsotypicProjection.exists_cont K N w0 k
end ArtinGalois.HarmonicFormComparison
