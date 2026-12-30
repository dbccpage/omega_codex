import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.LocalValues
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalValueIdentity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue

theorem standard_auxData {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k}
    {κ : ℕ} {O : ℝ} (S : Sys T Tw n gc g κ O) (hX : ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystem S) (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ)
    (hμ : IsSupportedOffS T Tw n gc μ) :
    ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S (ArtinGalois.AutomorphicHeckeAnalysis.L10.E0 S) (ArtinGalois.AutomorphicHeckeAnalysis.L10.T0 S) i μ (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ) := by
  have hex : ∃ x, ArtinGalois.AutomorphicHeckeAnalysis.L10.EOk S x := hX.2
  have hD : ∃ D, ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S (ArtinGalois.AutomorphicHeckeAnalysis.L10.E0 S) (ArtinGalois.AutomorphicHeckeAnalysis.L10.T0 S) i μ D := by
    simp only [ArtinGalois.AutomorphicHeckeAnalysis.L10.E0, ArtinGalois.AutomorphicHeckeAnalysis.L10.T0, dif_pos hex]
    exact hex.choose_spec.2.2.2.2.2.2 i μ hμ
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW
  rw [dif_pos hD]
  exact hD.choose_spec

theorem xLocId9N : XLocId9N := by
  intro hL hP hU hV
  obtain ⟨_, _, ⟨a, ε, rr, hIsL⟩, _⟩ := hL
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit.LocId9 ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hB g R
  obtain ⟨n2, h2⟩ := hU k k' L K hS T gc hB g R
  obtain ⟨n3, h3⟩ := hV k k' L K hS T gc hB g R
  refine ⟨max n2 n3, fun n hn O => ?_⟩
  obtain ⟨M2, h2⟩ := h2 n (le_trans (le_max_left _ _) hn) O
  obtain ⟨M3, h3⟩ := h3 n (le_trans (le_max_right _ _) hn) O
  refine ⟨max M2 M3, fun M₀ hM => ?_⟩
  obtain ⟨κ2, h2⟩ := h2 M₀ (le_trans (le_max_left _ _) hM)
  obtain ⟨κ3, h3⟩ := h3 M₀ (le_trans (le_max_right _ _) hM)
  refine ⟨max κ2 κ3, fun κ hκ Tw hTw S M hX hM0 hM1 r hr => ?_⟩
  have U := h2 κ (le_trans (le_max_left _ _) hκ) Tw hTw S M hX hM0 hM1 r hr
  have V := h3 κ (le_trans (le_max_right _ _) hκ) Tw hTw S M hX hM0 hM1 r hr
  obtain ⟨Av, εv, h0, hc, hεc, hZ, hval⟩ := V
  refine ⟨Av, εv, h0, hc, hεc, hZ, fun i μ hμ => ⟨U i μ hμ, ?_⟩⟩
  obtain ⟨f, hf1, hf2, hpure, -⟩ := standard_auxData S hX i μ hμ
  have hv := hval i μ hμ f hf1 hf2 hpure
  refine ⟨f, hf1, hf2, fun v c t => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨S', hPt, hw⟩ := hP k k' L K hS T r c t a ε rr hIsL
    obtain ⟨σ₁, σb, σ₂, e1, e2, e3⟩ := hw (g.Qs v h).w
    obtain ⟨ω, E, hT, hUn, hdual, hyp453⟩ := hpure.2.2.1 v h
    have hAd : IsAdmissibleSplitMean T g n r v h ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φs v h) c t (fun s => ∫ o, E.f o *
        (rankinSelbergGamma (g.Qs v h).D (E.τ₁ o) σ₁ (1 / 2 + s) * rankinSelbergGamma (g.Qs v h).Dm (E.τ₂ o) σ₂ (1 / 2 + s)) ∂E.μ) :=
      ⟨S', hPt, a, ε, rr, hIsL, σ₁, σb, σ₂, e1, e2, e3, ω, E, hT, hUn, rfl⟩
    exact ⟨_, hAd, (hv v c t).1 h a ε rr hIsL S' hPt σ₁ σb σ₂ e1 e2 e3 ω E hT hUn hdual hyp453⟩
  · obtain ⟨S', hPt, hw⟩ := hP k k' L K hS T r c t a ε rr hIsL
    obtain ⟨σ', -, -, e1, -, -⟩ := hw (g.Qi v h).w
    obtain ⟨ω, E, hT, hUn, hyp453⟩ := hpure.2.2.2 v h
    have hAd : IsAdmissibleInertMean T g n r v h ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φi v h) c t (fun s => ∫ o, E.f o *
        rankinSelbergGamma (g.Qi v h).Dx (E.τ o) σ' (1 / 2 + s) ∂E.μ) :=
      ⟨S', hPt, a, ε, rr, hIsL, σ', e1, ω, E, hT, hUn, rfl⟩
    exact ⟨_, hAd, (hv v c t).2 h a ε rr hIsL S' hPt σ' e1 ω E hT hUn hyp453⟩

end ArtinGaloisProofs.LocalValueIdentity

namespace ArtinGaloisProofs.LocalValueIdentity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue

theorem unitaryLocalIdentityOfLocalValue_holds : UnitaryLocalIdentityOfLocalValue := by
  intro hL hP hU hV
  obtain ⟨_, _, ⟨a, ε, rr, hIsL⟩, _⟩ := hL
  unfold LocId9U ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hB g R
  obtain ⟨n2, h2⟩ := hU k k' L K hS T gc hB g R
  obtain ⟨n3, h3⟩ := hV k k' L K hS T gc hB g R
  refine ⟨max n2 n3, fun n hn O => ?_⟩
  obtain ⟨M2, h2⟩ := h2 n (le_trans (le_max_left _ _) hn) O
  obtain ⟨M3, h3⟩ := h3 n (le_trans (le_max_right _ _) hn) O
  refine ⟨max M2 M3, fun M₀ hM => ?_⟩
  obtain ⟨κ2, h2⟩ := h2 M₀ (le_trans (le_max_left _ _) hM)
  obtain ⟨κ3, h3⟩ := h3 M₀ (le_trans (le_max_right _ _) hM)
  refine ⟨max κ2 κ3, fun κ hκ Tw hTw S M hX hM0 hM1 r hr => ?_⟩
  have U := h2 κ (le_trans (le_max_left _ _) hκ) Tw hTw S M hX hM0 hM1 r hr
  have V := h3 κ (le_trans (le_max_right _ _) hκ) Tw hTw S M hX hM0 hM1 r hr
  obtain ⟨Av, εv, h0, hc, hεc, hZ, hval⟩ := V
  refine ⟨Av, εv, h0, hc, hεc, hZ, fun i μ hμ => ?_⟩
  obtain ⟨f, hf1, hf2, hpure, -⟩ := standard_auxData S hX i μ hμ
  have hv := hval i μ hμ f hf1 hf2 hpure
  refine ⟨f, hf1, hf2, fun v c t => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨S', hPt, hw⟩ := hP k k' L K hS T r c t a ε rr hIsL
    obtain ⟨σ₁, σb, σ₂, e1, e2, e3⟩ := hw (g.Qs v h).w
    obtain ⟨-, E, -, hUn, hdual, hyp453⟩ := hpure.2.2.1 v h
    obtain ⟨ω, hT, hω⟩ := (U i μ hμ v).1 h
    have hAd : IsAdmissibleSplitMeanUnitary T g n r v h ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φs v h) c t (fun s => ∫ o, E.f o *
        (rankinSelbergGamma (g.Qs v h).D (E.τ₁ o) σ₁ (1 / 2 + s) * rankinSelbergGamma (g.Qs v h).Dm (E.τ₂ o) σ₂ (1 / 2 + s)) ∂E.μ) :=
      ⟨S', hPt, a, ε, rr, hIsL, σ₁, σb, σ₂, e1, e2, e3, ω, E, hT, hω, hUn, rfl⟩
    exact ⟨_, hAd, (hv v c t).1 h a ε rr hIsL S' hPt σ₁ σb σ₂ e1 e2 e3 ω E hT hUn hdual hyp453⟩
  · obtain ⟨S', hPt, hw⟩ := hP k k' L K hS T r c t a ε rr hIsL
    obtain ⟨σ', -, -, e1, -, -⟩ := hw (g.Qi v h).w
    obtain ⟨-, E, -, hUn, hyp453⟩ := hpure.2.2.2 v h
    obtain ⟨ω, hT, hω⟩ := (U i μ hμ v).2 h
    have hAd : InertAdmissibleMeanUnitary T g n r v h ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φi v h) c t (fun s => ∫ o, E.f o *
        rankinSelbergGamma (g.Qi v h).Dx (E.τ o) σ' (1 / 2 + s) ∂E.μ) :=
      ⟨S', hPt, a, ε, rr, hIsL, σ', e1, ω, E, hT, hω, hUn, rfl⟩
    exact ⟨_, hAd, (hv v c t).2 h a ε rr hIsL S' hPt σ' e1 ω E hT hUn hyp453⟩

end ArtinGaloisProofs.LocalValueIdentity
