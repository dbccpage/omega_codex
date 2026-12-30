import Gln.ArtinConjecture.GaloisFields.LFunctions.FlickerIntegrals.InertFunctionalEquation
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.ClosedStatements
set_option autoImplicit false
namespace ArtinGalois.EllipticWhittakerLocal
theorem l5c_holds : L5c := by
  intro F k _ _ _ _ _
  exact inertFunctionalEquation_holds
end ArtinGalois.EllipticWhittakerLocal
