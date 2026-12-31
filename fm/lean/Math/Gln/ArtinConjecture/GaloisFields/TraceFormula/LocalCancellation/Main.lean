import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalCancellation.KernelAssembly
import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalCancellation.FactorisationInert
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceClassKernel
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8

theorem yFactP_of (hHF : ArtinGalois.AutomorphicHeckeAnalysis.IsometricOrbitalFactorisation.KernelFactorizationIsometric) (hLS : ArtinGalois.AutomorphicHeckeAnalysis.LocalOrbitalFormalSeries.HLocS2) (hLI : ArtinGalois.AutomorphicHeckeAnalysis.LocalOrbitalFormalSeries.HLocI2)
    (hKS : ArtinGalois.AutomorphicHeckeAnalysis.SliceLocalFactorSeries.LinkS2) (hKI : ArtinGalois.AutomorphicHeckeAnalysis.SliceLocalFactorSeries.LinkI2) : YFactP := by
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  refine pre7_big _ _ ?_ (hHF h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20)
  intro k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r hRn hr hk r' hr'
  obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
  exact sliceFactorisationAtPlace_of_localFactors T gc g n O κ Tw S M r' (by omega) (hk r' hr') hLS hLI hKS hKI

theorem head_of_pieces (hHF : ArtinGalois.AutomorphicHeckeAnalysis.IsometricOrbitalFactorisation.KernelFactorizationIsometric) (hLS : ArtinGalois.AutomorphicHeckeAnalysis.LocalOrbitalFormalSeries.HLocS2) (hLI : ArtinGalois.AutomorphicHeckeAnalysis.LocalOrbitalFormalSeries.HLocI2)
    (hKS : ArtinGalois.AutomorphicHeckeAnalysis.SliceLocalFactorSeries.LinkS2) (hKI : ArtinGalois.AutomorphicHeckeAnalysis.SliceLocalFactorSeries.LinkI2) (hRg : ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.Reg) (hBL : ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.BddLoc)
    (hTD : ArtinGalois.AutomorphicHeckeAnalysis.KsU.TestD3) (hPE : ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.CompactMirabolicDatumExists) (hHP : ArtinGalois.AutomorphicHeckeAnalysis.DensityOnCountableFamily.HaarPEx)
    (hKSS : ArtinGalois.AutomorphicHeckeAnalysis.LocalDensitySplitInert.KSpecS) (hKSI : ArtinGalois.AutomorphicHeckeAnalysis.LocalDensitySplitInert.KSpecI) (hDX : ArtinGalois.AutomorphicHeckeAnalysis.ConditionalGenericData.DataX2) (hPC : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.AddCharLocalComponents)
    (hLM : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.LiftM) (hTV : ArtinGalois.AutomorphicHeckeAnalysis.SpectralTotalVariation.TotalVariationIndepOfPlaces) (spectralMeasure_kernel : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.ExistsSpectralDensities) : ConditionalLocalCancellation :=
  head_of (yFactP_of hHF hLS hLI hKS hKI) hRg hBL hTD hPE hHP hKSS hKSI hDX hPC hLM hTV spectralMeasure_kernel

end ArtinGaloisProofs.SliceClassKernel
