import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.CocycleApproximation.KummerReduction
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.BrauerHassePrinciple

set_option autoImplicit false

theorem ArtinGalois.BNodes9.h1SurjectiveOfKummer_holds : ArtinGalois.BNodes9.H1SurjectiveOfKummer := by
  unfold ArtinGalois.BNodes9.H1SurjectiveOfKummer
  intro hK
  exact ArtinGaloisProofs.CorestrictionAverage.red hK
