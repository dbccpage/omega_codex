import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.EulerSpherical
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.SphericalEigenvalues.Spherical.EulerPolynomial
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.PatchedFamilies
open Filter Topology Polynomial Main.LayerFamilies
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} {v : QPlace}

theorem exists_euler_sph (hF : Main.FamilyTheorems) (M : Model G B) (hv : v.char = J.p) (h : ¬ IsHida G v) :
    ∃ k P, IsEuler G B v k P ∧ P.natDegree = J.p := SphericalTraceIntegrality.isEuler hF M.base hv h

end ArtinSoluble.L.PatchedFamilies
