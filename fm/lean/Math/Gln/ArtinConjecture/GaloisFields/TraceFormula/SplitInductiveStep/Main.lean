import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.ProductReduction
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitInductiveStep.LeftReduction
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.EllipticWhittakerLocal.splitStepPosOfLeftProductForm_holds : ArtinGalois.EllipticWhittakerLocal.SplitStepPosOfLeftProductForm := by
  unfold ArtinGalois.EllipticWhittakerLocal.SplitStepPosOfLeftProductForm
  intro F k _ _ _ _ _ hLP hC hI hJ
  exact ArtinGaloisProofs.SplitOrbitStepPositive.assemble ArtinGaloisProofs.SplitOrbitStepPositive.redR_holds (ArtinGaloisProofs.SplitOrbitStepPositive.redL_of hLP) hC hI hJ
