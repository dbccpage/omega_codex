import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.AdmissibleConfigurations
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalValueIdentity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs

theorem _root_.ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs.xLocId9_holds : ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs.XLocId9 := by
  intro hL hA hU hV
  obtain ⟨_, _, ⟨a, ε, rr, hIsL⟩, _⟩ := hL
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit.LocId9 ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hB g R
  obtain ⟨n1, h1⟩ := hA k k' L K hS T gc hB g R
  obtain ⟨n2, h2⟩ := hU k k' L K hS T gc hB g R
  obtain ⟨n3, h3⟩ := hV k k' L K hS T gc hB g R
  refine ⟨max n1 (max n2 n3), fun n hn O => ?_⟩
  obtain ⟨M1, h1⟩ := h1 n (le_trans (le_max_left _ _) hn) O
  obtain ⟨M2, h2⟩ := h2 n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn) O
  obtain ⟨M3, h3⟩ := h3 n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn) O
  refine ⟨max M1 (max M2 M3), fun M₀ hM => ?_⟩
  obtain ⟨κ1, h1⟩ := h1 M₀ (le_trans (le_max_left _ _) hM)
  obtain ⟨κ2, h2⟩ := h2 M₀ (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM)
  obtain ⟨κ3, h3⟩ := h3 M₀ (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM)
  refine ⟨max κ1 (max κ2 κ3), fun κ hκ Tw hTw S M hX hM0 hM1 r hr => ?_⟩
  have A := h1 κ (le_trans (le_max_left _ _) hκ) Tw hTw S M hX hM0 hM1 r hr
  have U := h2 κ (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hκ) Tw hTw S M hX hM0 hM1 r hr
  have V := h3 κ (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hκ) Tw hTw S M hX hM0 hM1 r hr
  obtain ⟨Av, εv, h0, hc, hεc, hZ, hval⟩ := V
  refine ⟨Av, εv, h0, hc, hεc, hZ, fun i μ hμ => ⟨U i μ hμ, ?_⟩⟩
  obtain ⟨f, hf1, hf2, hf3⟩ := hval i μ hμ
  refine ⟨f, hf1, hf2, fun v c t => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨S', hP, σ₁, σb, σ₂, e1, e2, e3, ω, E, hT, hUn⟩ := (A a ε rr hIsL i μ hμ v c t).1 h
    have hAd : IsAdmissibleSplitMean T g n r v h ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φs v h) c t (fun s => ∫ o, E.f o *
        (rankinSelbergGamma (g.Qs v h).D (E.τ₁ o) σ₁ (1 / 2 + s) * rankinSelbergGamma (g.Qs v h).Dm (E.τ₂ o) σ₂ (1 / 2 + s)) ∂E.μ) :=
      ⟨S', hP, a, ε, rr, hIsL, σ₁, σb, σ₂, e1, e2, e3, ω, E, hT, hUn, rfl⟩
    exact ⟨_, hAd, (hf3 v c t).1 h _ hAd⟩
  · obtain ⟨S', hP, σ', e1, ω, E, hT, hUn⟩ := (A a ε rr hIsL i μ hμ v c t).2 h
    have hAd : IsAdmissibleInertMean T g n r v h ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φi v h) c t (fun s => ∫ o, E.f o *
        rankinSelbergGamma (g.Qi v h).Dx (E.τ o) σ' (1 / 2 + s) ∂E.μ) :=
      ⟨S', hP, a, ε, rr, hIsL, σ', e1, ω, E, hT, hUn, rfl⟩
    exact ⟨_, hAd, (hf3 v c t).2 h _ hAd⟩

end ArtinGaloisProofs.LocalValueIdentity
