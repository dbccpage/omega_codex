import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.WeightSumZeroFixedRank
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Weights.TotalWeightZeroGL
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.HarmonicCochainModel.wtZero2_holds : ArtinGalois.HarmonicCochainModel.WtZero2 := by
  unfold ArtinGalois.HarmonicCochainModel.WtZero2
  intro B D wt V _ _ σ hwt U Uw S f A hn hL _ hA hGE
  exact ArtinGaloisProofs.ScalarActionWeightSumZero.wtZero_of_eq D wt σ hwt U Uw S f A hn hL hA hGE
