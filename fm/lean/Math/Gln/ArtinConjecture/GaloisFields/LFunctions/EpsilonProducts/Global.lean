import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonProducts.LocalToGlobal
set_option autoImplicit false
open NumberField MeasureTheory Complex
open scoped Classical
noncomputable section
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedGammaFactor ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductPieces ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductCommonFactor ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductOverPlaces

theorem ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductOverPlaces.globalEpsilonOfLocalProduct_holds : ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductOverPlaces.GlobalEpsilonOfLocalProduct := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductOverPlaces.GlobalEpsilonOfLocalProduct
  intro hL hC hLLC hP hPE hG hT
  have L0 := hL hLLC hP hPE hG hT
  have C0 := hC hLLC hP hPE hG hT
  unfold EpsLocC ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems ForallTwistData at L0
  unfold EpsChgC ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems ForallTwistData at C0
  unfold GlobalEpsilonCommonFactorAll ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hB g R
  obtain ⟨n₁, h1⟩ := L0 k k' L K hS T gc hB g R
  obtain ⟨n₂, h2⟩ := C0 k k' L K hS T gc hB g R
  refine ⟨max n₁ n₂, fun n hn O => ?_⟩
  obtain ⟨M₁, h1⟩ := h1 n (le_of_max_le_left hn) O
  obtain ⟨M₂, h2⟩ := h2 n (le_of_max_le_right hn) O
  refine ⟨max M₁ M₂, fun M₀ hM₀ => ?_⟩
  obtain ⟨κ₁, h1⟩ := h1 M₀ (le_of_max_le_left hM₀)
  obtain ⟨κ₂, h2⟩ := h2 M₀ (le_of_max_le_right hM₀)
  refine ⟨max κ₁ κ₂, fun κ hκ Tw hTw S M hX h3 h4 r hr => ?_⟩
  exact ArtinGaloisProofs.EpsilonLocalToGlobal.core T gc g n Tw M r (h1 κ (le_of_max_le_left hκ) Tw hTw S M hX h3 h4 r hr)
    (h2 κ (le_of_max_le_right hκ) Tw hTw S M hX h3 h4 r hr)
