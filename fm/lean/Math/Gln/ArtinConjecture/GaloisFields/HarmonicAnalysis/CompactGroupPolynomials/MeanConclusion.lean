import Gln.ArtinConjecture.GaloisFields.Analysis.GaussianMoments.Assembly
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CauchySchwarzBound.Main
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CauchySchwarzBound.LocalToGlobal
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.LocalMoments.Main
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.LocalMoments.ProbabilityMeasure
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.EulerProductMeans.Main
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CompactGroupPolynomials.Conclusion
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CompactGroupPolynomials.Main
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.Hypercontractivity.Main
import Gln.ArtinConjecture.GaloisFields.NumberFields.Places.NormCount
set_option autoImplicit false

namespace ArtinGalois.GaussianLocalMoments

theorem compactGroupLemmaOfMoments_holds : ArtinGalois.GaussianLocalMoments.CompactGroupLemmaOfMoments := by
  intro hMD hHL
  have hP : LocalHaarProbabilities := ArtinGalois.GaussianLocalMoments.hProb_holds
  have hM : LowDegreeMomentsGaussian := ArtinGalois.GaussianLocalMoments.gaussianMomentsOfDerivatives_holds hMD
  have hCSM : TowerCauchySchwarzBound := ArtinGalois.GaussianLocalMoments.towerCauchySchwarzOfLocalSystems_holds hHL ArtinGalois.GaussianLocalMoments.cSofLoc_holds ArtinGalois.PW.placeNormCount_holds
  have hCS : LargeRankCauchySchwarzBound := by
    intro k k' L K _ _ _ _ hS T c
    obtain ⟨N₀, h⟩ := hCSM k k' L K hS T c
    exact ⟨N₀, fun Tw n gc D hB hN hle => h Tw n gc D hB hN hle (hP k k' L K hS T Tw n gc D)
      (hM k k' L K hS T Tw n gc D (hP k k' L K hS T Tw n gc D))⟩
  exact ArtinGalois.PW.compactGroupMomentBoundsOfClauses_holds ArtinGalois.PW.haarProbabilityClause_holds ArtinGalois.PW.supNormBoundClause_holds ArtinGalois.PW.fourthMomentBound_holds
    (ArtinGalois.GaussianLocalMoments.factorizationOverPlaces_holds hP hM hCS) ArtinGalois.PW.placeNormCount_holds

end ArtinGalois.GaussianLocalMoments
