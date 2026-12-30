import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalWeights.RieszStep
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedLocalWeights ArtinGalois.AutomorphicHeckeAnalysis.InertWeightAsaiFactor

theorem ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.inertBesselValue_holds : ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.I1b := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.I1b
  intro hC hSL hKI hPV hU _ _ _ _ _ _
  unfold ArtinGalois.AutomorphicHeckeAnalysis.InertWeightAsaiFactor.I1
  intro a1 a2 a3 a4 a5 a6 a7 a8
  have C := hC a1 a2 a3 a4 a5 a6 a7 a8
  have SL := hSL a1 a2 a3 a4 a5 a6 a7 a8
  have KI := hKI a1 a2 a3 a4 a5 a6 a7 a8
  have PV := hPV a1 a2 a3 a4 a5 a6 a7 a8
  unfold ForallGlobalChoices ForallTwistData at C SL KI PV ⊢
  intro k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ1, C⟩ := C k k' L K hS T gc hB g n O hn
  obtain ⟨κ2, SL⟩ := SL k k' L K hS T gc hB g n O hn
  obtain ⟨κ3, KI⟩ := KI k k' L K hS T gc hB g n O hn
  obtain ⟨κ4, PV⟩ := PV k k' L K hS T gc hB g n O hn
  refine ⟨max (max κ1 κ2) (max κ3 κ4), fun κ hκ Tw hTw S hSY v hv h => ?_⟩
  have h1 : κ ≥ κ1 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hκ
  have h2 : κ ≥ κ2 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hκ
  have h3 : κ ≥ κ3 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hκ
  have h4 : κ ≥ κ4 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hκ
  obtain ⟨c₀, hc₀⟩ := C κ h1 Tw hTw S hSY v hv h
  refine ⟨c₀, fun i τ π hM φ σ hφ hL W hW => ?_⟩
  obtain ⟨hinv, hherm, hinj, hpos⟩ := KI κ h3 Tw hTw S hSY v hv h i τ π hM φ σ hφ hL
  have hD := PV κ h4 Tw hTw S hSY v hv h i τ π hM φ σ hφ hL
  refine ArtinGaloisProofs.KirillovTranslateScaling.core (g.Qi v h) σ (nμ (g.Qi v h) (2 * n)) ((ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φi v h)
    (cpt (g.Qi v h).w (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)) W c₀ hW.1 hW.2.2 ?_
    (fun X hX => SL κ h2 Tw hTw S hSY v hv h i τ π hM φ σ hφ hL _ W hW X hX) hinv hherm hinj hpos
  intro W' hW'
  have hfun : (fun s => (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φi v h s * conj ((g.Qi v h).InertTestFunctionOfWhittaker W' s)) =
      fun s => c₀ * (ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.inertIntegralTranslateIndicator (g.Qi v h) (cpt (g.Qi v h).w (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)) s *
        conj ((g.Qi v h).InertTestFunctionOfWhittaker W' s)) := by
    funext s; rw [hc₀ i s, mul_assoc]
  rw [hfun, integral_const_mul, hU k _ (g.Qi v h) (2 * n) σ _ hD W' hW']
