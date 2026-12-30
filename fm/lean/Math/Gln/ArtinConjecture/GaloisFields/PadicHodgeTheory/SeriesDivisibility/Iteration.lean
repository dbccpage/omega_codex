import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.SeriesDivisibility.SplitDifference
set_option autoImplicit false

theorem ArtinGalois.CyclotomicTiltDescent.iter178b_holds : ArtinGalois.CyclotomicTiltDescent.Iter178b := by
  unfold ArtinGalois.CyclotomicTiltDescent.Iter178b
  intro h q _
  obtain ⟨hS, hT, hθ⟩ := h q
  exact ArtinGaloisProofs.iter178b.deltaE2 hS hT hθ
