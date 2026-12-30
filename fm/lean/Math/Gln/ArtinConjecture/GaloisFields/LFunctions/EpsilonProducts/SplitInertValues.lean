import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonProducts.LocalEigenvalues
import Gln.ArtinConjecture.GaloisFields.LFunctions.GammaFactors.UnramifiedParameter
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnramifiedEpsilonContinuity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedGammaFactor ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductPieces ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedEpsilonTempered

section body
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem split_val (hPE : ParEx) (hTG : TemperedIsGeneric) (hTw : EpsTw) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)
    (g : GlobalChoices k) (n r : ℕ) (Tw : Tower2 k) (i : ArtinGalois.PW.Fam Tw) (M : ℝ) (v : (places k).V) (h : (places k).split v)
    (c : Cf (base T) r) (hr : 0 < r) (hrn : r ≤ 2 * n + 1) (hv : v ∉ (W0 T Tw n gc).S) :
    ∃ F : (Fin c.1 → ℝ) → ℂ, Continuous F ∧ (∀ t, EpsPartS T gc g n r Tw i M v h c t (F t)) ∧
      ((∀ t y, EpsPartS T gc g n r Tw i M v h c t y → y = F t) ∨ ∀ t y, EpsPartS T gc g n r Tw i M v h c t y) := by
  obtain ⟨⟨c₀, e, f, u, H1⟩, -⟩ := hTw k k' L K hS T r c (g.Qs v h).w (g.Qs v h).D hr
  obtain ⟨-, ⟨c₀', e', f', u', H2⟩⟩ := hTw k k' L K hS T r c (g.Qs v h).w (g.Qs v h).Dm hr
  have hζ : (((W0 T Tw n gc).ζ i v : Circle) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  set F : (Fin c.1 → ℝ) → ℂ := fun t =>
    (c₀ ^ (2 * n + 1) * ((((W0 T Tw n gc).ζ i v : ℂ)) ^ (2 * n + 1)) ^ e *
      ((LocalCorrespondence.lf (g.Qs v h).w).q : ℂ) ^ ((((2 * n + 1 : ℕ) : ℤ) * f : ℤ) * (1 / 2 + (M : ℂ))) *
      Complex.exp (((2 * n + 1 : ℕ) : ℂ) * (((∑ b, u b * t b : ℝ)) : ℂ) * Complex.I)) *
    (c₀' ^ (2 * n + 1) * ((((W0 T Tw n gc).ζ i v : ℂ)) ^ (2 * n + 1))⁻¹ ^ e' *
      ((LocalCorrespondence.lf (g.Qs v h).w).q : ℂ) ^ ((((2 * n + 1 : ℕ) : ℤ) * f' : ℤ) * (1 / 2 + (M : ℂ))) *
      Complex.exp (((2 * n + 1 : ℕ) : ℂ) * (((∑ b, u' b * t b : ℝ)) : ℂ) * Complex.I)) with hF
  have hFt : ∀ t, EpsPartS T gc g n r Tw i M v h c t (F t) := by
    intro t
    unfold EpsPartS
    dsimp only
    intro a ε rr hL S hSp σ₁ σb σ₂ h1 h2 htrp τ₁ τ₂ hT1 hT2 hd hU
    rw [if_neg hv] at hU
    obtain ⟨g', hg'⟩ := hU
    obtain ⟨ts, hc, hnz, hprod, hps⟩ := eig g' _ hζ
    have hU1 : IsUnramifiedWithPowerSums τ₁ (psum ts) := unramifiedPowerSums_congr hg' (fun m _ => (hps m).symm)
    have gen1 : τ₁.Generic := hTG a ε rr hL _ _ τ₁ (by omega) hT1
    have hU2 : IsUnramifiedWithPowerSums τ₂ (psum (ts.map (·⁻¹))) := by
      intro a' ε' r' hL'
      obtain ⟨hunr, htr⟩ := hU1 a' ε' r' hL'
      exact ArtinGaloisProofs.UnramifiedTwistGammaFactor.dual_ps hunr (hL'.2.2.dual _ _ τ₁ τ₂ hd) ts hc htr
    have gen2 : τ₂.Generic := hTG a ε rr hL _ _ τ₂ (by omega) hT2
    have e1 := H1 t S hSp a ε rr hL σ₁ h1 (2 * n + 1) τ₁ ts hrn gen1 hc hnz hT1 hU1 (1 / 2 + (M : ℂ))
    have e2 := H2 t S hSp a ε rr hL σb σ₂ h2 htrp (2 * n + 1) τ₂ (ts.map (·⁻¹)) hrn gen2
      (by rw [Multiset.card_map, hc]) (by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hz
        exact inv_ne_zero (hnz y hy)) hT2 hU2 (1 / 2 + (M : ℂ))
    rw [e1, e2, Multiset.prod_map_inv, Multiset.map_id', hprod]
  refine ⟨F, by rw [hF]; fun_prop, hFt, ?_⟩
  by_cases hex : ∃ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr ∧
      ∃ τ₁ τ₂ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1), (rr _ _ τ₁).IsTemperedParameter ∧ (rr _ _ τ₂).IsTemperedParameter ∧ τ₁.IsDual τ₂ ∧
        ∃ g' : grp n ((places k).split v),
          IsUnramifiedWithPowerSums τ₁ fun m => ((((W0 T Tw n gc).ζ i v : ℂ) • g'.val.val) ^ m).trace
  · left
    intro t y hy
    obtain ⟨a, ε, rr, hL, τ₁, τ₂, hT1, hT2, hd, hg⟩ := hex
    obtain ⟨S, hSp, hw⟩ := hPE k k' L K hS T r c t a ε rr hL
    obtain ⟨σ₁, σb, σ₂, h1, h2, htrp⟩ := hw (g.Qs v h).w
    have k1 := hFt t
    unfold EpsPartS at hy k1
    dsimp only at hy k1
    rw [← hy a ε rr hL S hSp σ₁ σb σ₂ h1 h2 htrp τ₁ τ₂ hT1 hT2 hd (by rw [if_neg hv]; exact hg)]
    exact k1 a ε rr hL S hSp σ₁ σb σ₂ h1 h2 htrp τ₁ τ₂ hT1 hT2 hd (by rw [if_neg hv]; exact hg)
  · right
    intro t y
    unfold EpsPartS
    dsimp only
    intro a ε rr hL S hSp σ₁ σb σ₂ h1 h2 htrp τ₁ τ₂ hT1 hT2 hd hU
    rw [if_neg hv] at hU
    exact absurd ⟨a, ε, rr, hL, τ₁, τ₂, hT1, hT2, hd, hU⟩ hex

theorem inert_val (hPE : ParEx) (hTG : TemperedIsGeneric) (hTw : EpsTw) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS)
    (g : GlobalChoices k) (n r : ℕ) (M : ℝ) (v : (places k).V) (h : ¬ (places k).split v)
    (c : Cf (base T) r) (hr : 0 < r) (hrn : r ≤ 2 * n + 1) :
    ∃ F : (Fin c.1 → ℝ) → ℂ, Continuous F ∧ (∀ t, EpsPartI T g n r M v h c t (F t)) ∧
      ((∀ t y, EpsPartI T g n r M v h c t y → y = F t) ∨ ∀ t y, EpsPartI T g n r M v h c t y) := by
  obtain ⟨⟨c₀, e, f, u, H1⟩, -⟩ := hTw k k' L K hS T r c (g.Qi v h).w (g.Qi v h).Dx hr
  set F : (Fin c.1 → ℝ) → ℂ := fun t =>
    c₀ ^ (2 * n + 1) * ((1 : ℂ) ^ (2 * n + 1)) ^ e *
      ((LocalCorrespondence.lf (g.Qi v h).w).q : ℂ) ^ ((((2 * n + 1 : ℕ) : ℤ) * f : ℤ) * (1 / 2 + (M : ℂ))) *
      Complex.exp (((2 * n + 1 : ℕ) : ℂ) * (((∑ b, u b * t b : ℝ)) : ℂ) * Complex.I) with hF
  have hFt : ∀ t, EpsPartI T g n r M v h c t (F t) := by
    intro t
    unfold EpsPartI
    intro a ε rr hL S hSp σ' h1 τ hT hU
    obtain ⟨g', hg'⟩ := hU
    obtain ⟨ts, hc, hnz, hprod, hps⟩ := eig g' (1 : ℂ) one_ne_zero
    have hU1 : IsUnramifiedWithPowerSums τ (psum ts) := unramifiedPowerSums_congr hg' (fun m _ => by rw [hps m, one_smul])
    have gen1 : τ.Generic := hTG a ε rr hL _ _ τ (by omega) hT
    have e1 := H1 t S hSp a ε rr hL σ' h1 (2 * n + 1) τ ts hrn gen1 hc hnz hT hU1 (1 / 2 + (M : ℂ))
    rw [e1, hprod]
  refine ⟨F, by rw [hF]; fun_prop, hFt, ?_⟩
  by_cases hex : ∃ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr ∧
      ∃ τ : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1), (rr _ _ τ).IsTemperedParameter ∧
        ∃ g' : grp n ((places k).split v), IsUnramifiedWithPowerSums τ fun m => (g'.val.val ^ m).trace
  · left
    intro t y hy
    obtain ⟨a, ε, rr, hL, τ, hT, hg⟩ := hex
    obtain ⟨S, hSp, hw⟩ := hPE k k' L K hS T r c t a ε rr hL
    obtain ⟨σ₁, -, -, h1, -, -⟩ := hw (g.Qi v h).w
    rw [← hy a ε rr hL S hSp σ₁ h1 τ hT hg]
    exact hFt t a ε rr hL S hSp σ₁ h1 τ hT hg
  · right
    intro t y a ε rr hL S hSp σ' h1 τ hT hU
    exact absurd ⟨a, ε, rr, hL, τ, hT, hU⟩ hex

end body
end ArtinGaloisProofs.UnramifiedEpsilonContinuity
