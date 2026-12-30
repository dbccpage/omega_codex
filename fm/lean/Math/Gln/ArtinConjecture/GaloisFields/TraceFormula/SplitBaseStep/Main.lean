import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitBaseStep.Step
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal

theorem splitStepZeroOfFibrewiseChange_holds : ArtinGalois.EllipticWhittakerLocal.SplitStepZeroOfFibrewiseChange := by
  intro F k _ _ _ _ _ hc hi _
  exact ArtinGaloisProofs.SplitOrbitStepZero.step hc hi

end ArtinGalois.EllipticWhittakerLocal
