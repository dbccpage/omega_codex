import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ShuffleProductCycle.GaussianConeIntegral
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ShuffleProductCycle.OrthantPolarCoordinates
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.z6cyc2

theorem coneVar_holds : ConeVar := fun J _ n o F h => orthant_polar_coordinates J n o F h

end ArtinGaloisProofs.z6cyc2
