import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitPointwiseStep.StabiliserOfInvariance
import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.ChangeOfCoordinates
set_option autoImplicit false
theorem ArtinGalois.EllipticWhittakerLocal.yPtB3_holds : ArtinGalois.EllipticWhittakerLocal.InertPointwiseReductionAllFields := by
  unfold ArtinGalois.EllipticWhittakerLocal.InertPointwiseReductionAllFields
  intro F k _ _ _ _ _ hS hR hA
  exact ArtinGaloisProofs.PointwiseOrbitStep.pointwiseStep_of_stabiliser hS hR hA

theorem ArtinGalois.EllipticWhittakerLocal.yStab2_holds : ArtinGalois.EllipticWhittakerLocal.YStab2 := by
  unfold ArtinGalois.EllipticWhittakerLocal.YStab2
  intro F k _ _ _ _ _ h
  exact ArtinGaloisProofs.PointwiseOrbitStep.stab_of_leftCol h
