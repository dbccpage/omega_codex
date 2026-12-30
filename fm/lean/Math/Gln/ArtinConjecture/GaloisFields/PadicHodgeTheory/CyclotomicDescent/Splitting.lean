import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicDescent.CoordinateSplitting
set_option autoImplicit false
open ArtinGalois.CyclotomicTiltDescent

theorem ArtinGalois.CyclotomicTiltDescent.split178b_holds : ArtinGalois.CyclotomicTiltDescent.Split178b := by
  unfold ArtinGalois.CyclotomicTiltDescent.Split178b
  intro h q _
  exact ArtinGaloisProofs.split178b2.splitS2 (h q).1 (h q).2
