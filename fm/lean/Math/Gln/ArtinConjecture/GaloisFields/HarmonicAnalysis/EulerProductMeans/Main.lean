import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.EulerProductMeans.Conclusion
set_option autoImplicit false
open ArtinGalois.GaussianLocalMoments in
theorem ArtinGalois.GaussianLocalMoments.factorizationOverPlaces_holds : ArtinGalois.GaussianLocalMoments.MomentLemmaOfLargeRankBound := by
  unfold ArtinGalois.GaussianLocalMoments.MomentLemmaOfLargeRankBound
  exact fun hP hM hC => ArtinGaloisProofs.FactorizationOverPlaces.secondCompactGroupLemmaClause_of_parts hP hM hC
