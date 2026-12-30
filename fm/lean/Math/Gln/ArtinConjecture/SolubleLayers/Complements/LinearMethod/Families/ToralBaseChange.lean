import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Hypotheses.Interpolation
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.SphericalEigenvalues.Toral
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Fam
variable {J : ArtinGalois.Fam.Base} (B : Base J.p)

theorem toralOfBC (h : B.toZ.Fits) : ToralOfBC B := PatchedFamilies.toralOfBC B

end ArtinSoluble.L.Fam
