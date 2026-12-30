import Gln.ArtinConjecture.GaloisFields.LFunctions.FlickerIntegrals.SplitFunctionalEquation
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.ClosedStatements
set_option autoImplicit false
namespace ArtinGalois.EllipticWhittakerLocal
theorem splitFlickerGammaAllFields_holds : SplitFlickerGammaAllFields := by
  intro F k _ _ _ _ _
  exact split_flicker_functional_equation
end ArtinGalois.EllipticWhittakerLocal
