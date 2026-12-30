import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitBaseStep.Step
set_option autoImplicit false

theorem ArtinGalois.EllipticWhittakerLocal.inertStepZeroOfOrbitIntegrable_holds : ArtinGalois.EllipticWhittakerLocal.InertStepZeroOfOrbitIntegrable := by
  unfold ArtinGalois.EllipticWhittakerLocal.InertStepZeroOfOrbitIntegrable
  intro F k _ _ _ _ _ hI2 _ hCI hcore
  exact ArtinGaloisProofs.InertOrbitStepZero.main hI2 hCI hcore
