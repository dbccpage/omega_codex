import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValueAssembly.ReductionToHighRank
import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.Main
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.MonomialIntegralShift.final_holds : ArtinGalois.MonomialIntegralShift.Final := by
  unfold ArtinGalois.MonomialIntegralShift.Final
  exact ArtinGaloisProofs.A6Final.final_of_high ArtinGalois.MeanValueTheory.high_holds
