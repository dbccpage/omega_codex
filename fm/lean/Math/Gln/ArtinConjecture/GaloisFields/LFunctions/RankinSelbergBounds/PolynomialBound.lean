import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.PoleFactor
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.PW.firstEstimateOfUniformBridge_holds : ArtinGalois.PW.FirstEstimateOfUniformBridge := by
  unfold ArtinGalois.PW.FirstEstimateOfUniformBridge
  intro hq _ _ _ hHT _ _ _ _ _ k k' L K _ _ _ _ hS T hB
  exact ArtinGaloisProofs.a4c.main hq hHT k k' L K hS T hB
