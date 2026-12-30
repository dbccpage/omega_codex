import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Hypotheses.Interpolation
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.SphericalEigenvalues.AuxiliaryFamilyLinear
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Fam
variable {J : ArtinGalois.Fam.Base} (B : Base J.p)

theorem spectralFunctionsAnalytic_of_familyTheorems (h : Main.FamilyTheorems) : SpectralFunctionsAnalytic B := PatchedFamilies.Lims.spectralFunctionsAnalytic_base_of_familyTheorems B h
end ArtinSoluble.L.Fam
