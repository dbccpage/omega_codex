import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.InertWhittakerFunction
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.ClosedStatements
set_option autoImplicit false
namespace ArtinGalois.EllipticWhittakerLocal
theorem inertUnramifiedWhittakerAllFields_holds : InertUnramifiedWhittakerAllFields := by
  intro F k _ _ _ _ _
  exact inertUnramifiedWhittakerClaim_holds
end ArtinGalois.EllipticWhittakerLocal
