import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.SplitPlace
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.ClosedStatements
set_option autoImplicit false
namespace ArtinGalois.EllipticWhittakerLocal
theorem splitWhittakerProductAllFields_holds : SplitWhittakerProductAllFields := by
  intro F k _ _ _ _ _
  exact splitWhittakerProductOfUnique_holds
end ArtinGalois.EllipticWhittakerLocal
