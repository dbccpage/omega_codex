import Gln.ArtinConjecture.GaloisFields.Statements.FamilyModels.ModelFromMarkedPrimes
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilyModel.Reduction
set_option autoImplicit false

theorem ArtinGalois.ModelFromMarkedPrimes.hecke_model_holds : ArtinGalois.ModelFromMarkedPrimes.ModelSecondHalfOfMarkedPrimes := by
  unfold ArtinGalois.ModelFromMarkedPrimes.ModelSecondHalfOfMarkedPrimes ArtinGalois.ModelFromMarkedPrimes.MarksEx
  intro hM hI
  exact ArtinGaloisProofs.DeformationModelRings.reduce (by unfold ArtinGaloisProofs.DeformationModelRings.MarksEx; exact hM) hI
