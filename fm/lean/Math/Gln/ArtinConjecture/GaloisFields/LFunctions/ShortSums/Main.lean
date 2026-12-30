import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
import Gln.ArtinConjecture.GaloisFields.LFunctions.ShortSums.TrivialBound
set_option autoImplicit false

theorem ArtinGalois.MeanValueTheory.short_holds : ArtinGalois.MeanValueTheory.Short := by
  unfold ArtinGalois.MeanValueTheory.Short
  exact fun hT _ => ArtinGaloisProofs.A6Short.short hT

theorem ArtinGalois.MeanValueTheory.crudeBound_holds : ArtinGalois.MeanValueTheory.TrivialSumBoundReduction := by
  unfold ArtinGalois.MeanValueTheory.TrivialSumBoundReduction
  exact fun hT h71 => ArtinGaloisProofs.A6Short.trivialSumBound_of_bias hT h71
