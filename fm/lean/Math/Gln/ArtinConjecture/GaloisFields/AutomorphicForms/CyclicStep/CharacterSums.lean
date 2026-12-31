import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.CyclicMultiplicities
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicStep.RestrictedMultiplicities
set_option autoImplicit false

theorem ArtinGalois.CyclicMultiplicityStep.step2cB_holds : ArtinGalois.CyclicMultiplicityStep.Step2cB := by
  unfold ArtinGalois.CyclicMultiplicityStep.Step2cB
  exact ArtinGaloisProofs.step2c2.main
