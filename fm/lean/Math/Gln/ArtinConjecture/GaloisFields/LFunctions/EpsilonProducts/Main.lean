import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.ProductWithConstant
set_option autoImplicit false
open NumberField MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EpsilonProductsMain
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedGammaFactor ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductPieces ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductCommonFactor

theorem assemble : ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductCommonFactor.EpsilonProductWithFactorOfPieces := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductCommonFactor.EpsilonProductWithFactorOfPieces
  intro hA hB hC hLLC hPrem hPar hGam hT
  have A := hA hLLC hPrem hPar hGam hT
  have B := hB hLLC hPrem hPar hGam hT
  have C := hC hLLC hPrem hPar hGam hT
  unfold EpsUnrC at A
  unfold SplitEpsilonPartsContinuousAll at B
  unfold GlobalEpsilonCommonFactorAll at C
  unfold EpsProd9K
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems ArtinGalois.AsaiFamilyMasses.ForallTwistData at A B C ⊢
  intro k i1 i2 k' L K i3 i4 hS T gc hb g R
  obtain ⟨n1, A⟩ := A k k' L K hS T gc hb g R
  obtain ⟨n2, B⟩ := B k k' L K hS T gc hb g R
  obtain ⟨n3, C⟩ := C k k' L K hS T gc hb g R
  refine ⟨max n1 (max n2 n3), fun n hn O => ?_⟩
  obtain ⟨M1, A⟩ := A n (le_trans (le_max_left _ _) hn) O
  obtain ⟨M2, B⟩ := B n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn) O
  obtain ⟨M3, C⟩ := C n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn) O
  refine ⟨max M1 (max M2 M3), fun M₀ hM => ?_⟩
  obtain ⟨κ1, A⟩ := A M₀ (le_trans (le_max_left _ _) hM)
  obtain ⟨κ2, B⟩ := B M₀ (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM)
  obtain ⟨κ3, C⟩ := C M₀ (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM)
  refine ⟨max κ1 (max κ2 κ3), fun κ hκ Tw hTw S M hSX h1 h2 r hr => ?_⟩
  have a := A κ (le_trans (le_max_left _ _) hκ) Tw hTw S M hSX h1 h2 r hr
  have b := B κ (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hκ) Tw hTw S M hSX h1 h2 r hr
  have c := C κ (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hκ) Tw hTw S M hSX h1 h2 r hr a b
  refine ⟨fun i v c' t => ⟨fun h => ?_, a.1 i v c' t |>.2⟩, fun i v c' => ?_, c⟩
  · by_cases hv : v ∈ (W0 T Tw n gc).S
    · exact b.1 i v c' t hv h
    · exact (a.1 i v c' t).1 h hv
  · by_cases hs : (places k).split v
    · by_cases hv : v ∈ (W0 T Tw n gc).S
      · exact b.2 i v c' hs hv
      · exact a.2 i v c' (Or.inr hv)
    · exact a.2 i v c' (Or.inl hs)

end ArtinGaloisProofs.EpsilonProductsMain

theorem ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductCommonFactor.epsilonProductWithFactorOfPieces_holds : ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductCommonFactor.EpsilonProductWithFactorOfPieces := ArtinGaloisProofs.EpsilonProductsMain.assemble
