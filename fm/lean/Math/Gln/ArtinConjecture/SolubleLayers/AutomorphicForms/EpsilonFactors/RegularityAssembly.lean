import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.EpsilonFactors.NodeEquivalences
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Sv
namespace ArtinSoluble.X.L7
theorem sliceRegularity_of_bounds (hPt : SD.IntegrandPointwiseDifferentiable) (hC : SD.IntegrandPointwiseContinuous) (hN : SD.NeighbourhoodMajorantIntegral) (hAR : Th.ArchReg) (hU : Unimod) (hc : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd)
    (hSup : SliceSupportBound) (hDec : SliceDecayBound) (hT : SliceThetaMajorantBound) (hLvl : LocalSlicePieces.SlLvl) (hψ : PsiLoc) : ArtinGalois.AutomorphicHeckeAnalysis.L13.SliceRegularitySizedData :=
  sliceRegularity_of_sized (sizedSliceRegularity_of_bounds hPt hC hN hAR hU hc hSup hDec hT hLvl hψ)
theorem standardSystemEstimate_of (h : ArtinGalois.AutomorphicHeckeAnalysis.L13.SizedEpsilonComparison) (a : L10.MixSize) (b : L10.StandardSystemMeanProductLimit) (c : L10.StandardSystemTruncationsExist) (d : L10.StandardSystemTruncationsConverge) (e : L10.StandardSystemTruncationsAgree) : ArtinGalois.AutomorphicHeckeAnalysis.L10.StandardSystemEstimate :=
  join (epsilon_statement_of_heckeBorelCalculus h) a b c d e
end ArtinSoluble.X.L7
