import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.LocalEulerCharacteristic.FiniteModules
set_option autoImplicit false
open ArtinGalois.TateEulerCharacteristic

theorem ArtinGalois.TateEulerCharacteristic.tateEulerOfLimitEuler_holds : ArtinGalois.TateEulerCharacteristic.TateEulerOfLimitEuler := by
  unfold ArtinGalois.TateEulerCharacteristic.TateEulerOfLimitEuler
  intro h
  unfold ArtinGalois.PadicHodgeTateDualityStatements.TateEulerC
  intro q _
  exact h q ArtinGaloisProofs.FiniteEulerCharacteristic.finEuler
