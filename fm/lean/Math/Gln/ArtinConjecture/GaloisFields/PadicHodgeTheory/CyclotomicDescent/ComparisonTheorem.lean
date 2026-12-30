import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.CircleModules
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicDescent.KernelCokernelBound
set_option autoImplicit false

theorem ArtinGalois.CircleBaseChangeModule.thm4j2_holds : ArtinGalois.CircleBaseChangeModule.Thm4j2 := by
  unfold ArtinGalois.CircleBaseChangeModule.Thm4j2
  intro h q _
  obtain ⟨hS, hM, hC, _⟩ := h q
  exact ArtinGaloisProofs.thm4.reduce hS hM (fun hp hCirc hOpen hAS => hC hp hS hM hCirc hOpen hAS)
