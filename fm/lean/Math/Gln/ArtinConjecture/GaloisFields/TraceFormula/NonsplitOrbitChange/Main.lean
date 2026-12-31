import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitSectionCoordinates.Main
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.EllipticWhittakerLocal.orbitSectionsMatchingAllFields_holds : ArtinGalois.EllipticWhittakerLocal.OrbitSectionsMatchingAllFields := by
  unfold ArtinGalois.EllipticWhittakerLocal.OrbitSectionsMatchingAllFields
  intro F k _ _ _ _ _
  exact ArtinGaloisProofs.ThetaBlockAlgebra.theta_holds
