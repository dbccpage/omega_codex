import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.SplitWhittakerFunction
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.ClosedStatements
set_option autoImplicit false
namespace ArtinGalois.EllipticWhittakerLocal
theorem splitUnramifiedWhittakerAllFields_holds : SplitUnramifiedWhittakerAllFields := by
  intro F k _ _ _ _ _
  exact splitUnramifiedWhittakerClaim_holds
end ArtinGalois.EllipticWhittakerLocal
