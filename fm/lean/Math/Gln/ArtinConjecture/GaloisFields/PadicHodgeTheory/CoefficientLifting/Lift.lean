import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CoefficientLifting.LiftCoordinates
set_option autoImplicit false

theorem ArtinGalois.PadicHodgeTateDualityStatements.lift178C_holds : ArtinGalois.PadicHodgeTateDualityStatements.Lift178C := by
  unfold ArtinGalois.PadicHodgeTateDualityStatements.Lift178C
  intro q _
  exact ArtinGaloisProofs.lift178.main
