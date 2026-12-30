import Gln.ArtinConjecture.GaloisFields.LFunctions.SupercuspidalPlaces.MonomialHolomorphy
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
noncomputable section
open NumberField MeasureTheory Complex
open scoped Classical
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGalois.AutomorphicHeckeAnalysis.LocalValueStripIdentity ArtinGalois.AutomorphicHeckeAnalysis.SupercuspidalFamilyLocalValue ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductConstancy
namespace ArtinGaloisProofs.GammaEpsilonAtRamifiedPlaces

section body
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem supercuspidalLocalValueAt_of_epsilon_constantAt (hPG : ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniquenessFixedData.ParGen) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ)
    (O : ℝ) (κ : ℕ) (Tw : Tower2 k) (S : Sys T Tw n gc g κ O) (M : ℝ) (r : ℕ) (hr0 : 0 < r) (hrn : r ≤ n)
    (hE : EpsConstB T gc g n O κ Tw S M r) : SupercuspidalFamilyMean T gc g n O κ Tw S M r := by
  have hrN : r < 2 * n + 1 := by omega
  intro i μ hoff f hf1 hf2 hpure v hv c t
  refine ⟨fun h hy a ε rr hL S' hpt σ₁ σb σ₂ hs1 hs2 htr ω E hT hU hdual hloc hsc => ?_,
    fun h hy a ε rr hL S' hpt σ' hs ω E hT hU hp hsc => ?_⟩
  · have hPGv := hPG k k' L K hS T r c t S' hpt a ε rr hL (g.Qs v h).w
    have g1 : σ₁.Generic := (hPGv.1 σ₁ hs1).1
    have g2 : σ₂.Generic := (hPGv.2 σb σ₂ hs2 htr).1
    have hconst := hE i μ hoff f hf1 hf2 hpure v hv c t h hy a ε rr hL S' hpt σ₁ σb σ₂ hs1 hs2 htr ω E hT hU hdual
      hloc hsc
    have key1 := fun o => gam_eps hL (g.Qs v h).D hr0 hrN (E.τ₁ o) (E.τ₂ o) σ₁ (hsc o).1 (hsc o).2.2.1 (hdual o)
      (hsc o).2.1 g1
    have key2 := fun o => gam_eps hL (g.Qs v h).Dm hr0 hrN (E.τ₂ o) (E.τ₁ o) σ₂ (hsc o).2.2.1 (hsc o).1
      (isDual_symm (hdual o)) (hsc o).2.2.2 g2
    have := E.prob
    obtain ⟨o₀⟩ := nonempty_of_prob E.μ
    obtain ⟨c₁, j₁, -, hc₁⟩ := (key1 o₀).2
    obtain ⟨c₂, j₂, -, hc₂⟩ := (key2 o₀).2
    set G : ℂ → ℂ := fun s => rankinSelbergEpsilon (g.Qs v h).D (E.τ₁ o₀) σ₁ (1 / 2 + s) * rankinSelbergEpsilon (g.Qs v h).Dm (E.τ₂ o₀) σ₂ (1 / 2 + s)
      with hGdef
    have hG : Differentiable ℂ G := by
      have e : G = fun s => (c₁ * (((g.Qs v h).x.q : ℂ) ^ (-(1 / 2 + s))) ^ j₁) *
          (c₂ * (((g.Qs v h).x.q : ℂ) ^ (-(1 / 2 + s))) ^ j₂) := by
        funext s; simp only [hGdef, hc₁, hc₂]
      rw [e]
      exact (mono_diff c₁ j₁).mul (mono_diff c₂ j₂)
    have hval : G M = familyEpsilonPart T gc g n r Tw M i v c t := by
      unfold familyEpsilonPart
      rw [dif_pos h, dif_pos hy]
      have temp := E.temp a ε rr hL o₀
      exact hy.choose_spec a ε rr hL S' hpt σ₁ σb σ₂ hs1 hs2 htr (E.τ₁ o₀) (E.τ₂ o₀) temp.1 temp.2 (hdual o₀)
        (by split_ifs with hh <;> first | exact (hloc o₀).2.2 | exact absurd hv hh)
    rw [← hval]
    refine contAt_const E.μ _ G hG (fun o s => ?_) M
    rw [(hloc o).1, one_mul, (key1 o).1, (key2 o).1, hconst o o₀]
  · exfalso
    have := E.prob
    obtain ⟨o₀⟩ := nonempty_of_prob E.μ
    obtain ⟨p, -, -, hp'⟩ := hp
    have hunr := ((hp' o₀).2 a ε rr hL).1
    have hirr := (hL.2.2.sc _ _ (E.τ o₀) (by omega)).1 (hsc o₀).1
    exact unr_irr_false _ hunr hirr (by omega)
end body

end ArtinGaloisProofs.GammaEpsilonAtRamifiedPlaces
