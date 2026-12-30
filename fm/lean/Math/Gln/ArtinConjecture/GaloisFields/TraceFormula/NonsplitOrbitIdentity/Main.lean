import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitIdentity.FromPointwiseIdentity
import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitIdentity.FromChangeOfVariables
set_option autoImplicit false

theorem ArtinGalois.EllipticWhittakerLocal.orbitalFibreIdentityOfParts_holds : ArtinGalois.EllipticWhittakerLocal.OrbitalFibreIdentityOfParts := by
  unfold ArtinGalois.EllipticWhittakerLocal.OrbitalFibreIdentityOfParts
  intro F k _ _ _ _ _ hC hI hH
  exact ArtinGaloisProofs.a5y_a59.of_parts hC hI hH

theorem ArtinGalois.EllipticWhittakerLocal.orbitIdentityPosOfMatching_holds : ArtinGalois.EllipticWhittakerLocal.OrbitIdentityPosOfMatching := by
  unfold ArtinGalois.EllipticWhittakerLocal.OrbitIdentityPosOfMatching
  intro F k _ _ _ _ _ hT
  exact ArtinGaloisProofs.a5y_a59.core_of_theta hT
