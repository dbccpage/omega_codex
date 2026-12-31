import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonProducts.ContinuousChoice
set_option autoImplicit false
open NumberField MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RamifiedPlacesEpsilonPart
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedGammaFactor ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductPieces ArtinGalois.AutomorphicHeckeAnalysis.EpsilonOnSParameter

section core
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem epsilonParts_unique_or_forall (hE : EpsParT) (hCF : ArtinGalois.AutomorphicAnalyticInputs.LocalComponentsExistUnique₂) (hPar : ParEx) (htemperedMember : SplitFamilyTemperedMember)
    (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (hb : BaseField k) (g : GlobalChoices k) (n : ℕ) (Tw : Tower2 k)
    (hTw : Tw.N = 2 * n + 1) (M : ℝ) (r : ℕ) (i : ArtinGalois.PW.Fam Tw) (v : (places k).V) (h : (places k).split v)
    (hv : v ∈ (W0 T Tw n gc).S) (c : Cf (base T) r) :
    (∃ Y : (Fin c.1 → ℝ) → ℂ, Continuous Y ∧ (∀ t, EpsPartS T gc g n r Tw i M v h c t (Y t)) ∧
      ∀ t y, EpsPartS T gc g n r Tw i M v h c t y → y = Y t) ∨
    ∀ t y, EpsPartS T gc g n r Tw i M v h c t y := by
  by_cases hW : ∃ (a' : LocalCorrespondence.ArtinMapFamily) (ε' : LocalCorrespondence.EpsilonFactorFunction) (rr' : LocalCorrespondence.Rec) (_ : LocalCorrespondence.IsLocalLanglandsData a' ε' rr')
      (τ₁' τ₂' : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1)), (rr' _ _ τ₁').IsTemperedParameter ∧ (rr' _ _ τ₂').IsTemperedParameter ∧ τ₁'.IsDual τ₂' ∧
      ∀ t' ∈ i.2.1, ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) hφ,
        Tw.Member i.1 t' ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ → ArtinGalois.Aut.Loc (g.Qs v h).w φ τ₁'
  · obtain ⟨a', ε', rr', hL', τ₁', τ₂', hT1', hT2', hd', hloc'⟩ := hW
    obtain ⟨F, F₀, hF, hF₀, hFe⟩ := hE k k' L K hS T r c (g.Qs v h).w (g.Qs v h).D (2 * n + 1) τ₁' (1 / 2 + M)
    obtain ⟨F₁, F₂, hF₁, hF₂, hF₂e⟩ := hE k k' L K hS T r c (g.Qs v h).w (g.Qs v h).Dm (2 * n + 1) τ₂' (1 / 2 + M)
    obtain ⟨⟨t0, ht0, φ0, hφ0, hm0⟩, -⟩ := htemperedMember k k' L K hS T gc hb g n Tw hTw i v h hv a' ε' rr' hL'
    have hl0 := hloc' t0 ht0 φ0 hφ0 hm0
    refine Or.inl ⟨fun t => F t * F₂ t, hF.mul hF₂, fun t => ?_, fun t y hy => ?_⟩
    · intro a ε rr hL S hSp σ₁ σb σ₂ hs1 hsb htr τ₁ τ₂ hT1 hT2 hd hloc
      rw [if_pos hv] at hloc
      have i1 : τ₁.Iso τ₁' := ((hCF a' ε' rr' hL' k (⟨2 * n + 1, Nat.succ_pos _, φ0, hφ0⟩ : RamanujanSelberg.Form k) hl0.1).1
        (g.Qs v h).w).2 τ₁ τ₁' (hloc t0 ht0 φ0 hφ0 hm0) hl0
      have i2 : τ₂.Iso τ₂' := irr_dual hL' i1 hd hd'
      rw [eps_iso _ σ₁ i1, eps_iso _ σ₂ i2, (hFe t S hSp a ε rr hL).1 σ₁ hs1, (hF₂e t S hSp a ε rr hL).2 σb σ₂ hsb htr]
    · obtain ⟨S, hSp, hσ⟩ := hPar k k' L K hS T r c t a' ε' rr' hL'
      obtain ⟨σ₁, σb, σ₂, hs1, hsb, htr⟩ := hσ (g.Qs v h).w
      have := hy a' ε' rr' hL' S hSp σ₁ σb σ₂ hs1 hsb htr τ₁' τ₂' hT1' hT2' hd' (by rw [if_pos hv]; exact hloc')
      rw [← this, (hFe t S hSp a' ε' rr' hL').1 σ₁ hs1, (hF₂e t S hSp a' ε' rr' hL').2 σb σ₂ hsb htr]
  · refine Or.inr fun t y => ?_
    intro a ε rr hL S hSp σ₁ σb σ₂ hs1 hsb htr τ₁ τ₂ hT1 hT2 hd hloc
    rw [if_pos hv] at hloc
    exact absurd ⟨a, ε, rr, hL, τ₁, τ₂, hT1, hT2, hd, hloc⟩ hW

theorem core (hE : EpsParT) (hCF : ArtinGalois.AutomorphicAnalyticInputs.LocalComponentsExistUnique₂) (hPar : ParEx) (htemperedMember : SplitFamilyTemperedMember)
    (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (hb : BaseField k) (g : GlobalChoices k) (n : ℕ) (Tw : Tower2 k)
    (hTw : Tw.N = 2 * n + 1) (M : ℝ) (r : ℕ) : SplitEpsilonPartsContinuous T gc g n Tw M r := by
  refine ⟨fun i v c t hv h => ?_, fun i v c h hv => ?_⟩
  · rcases epsilonParts_unique_or_forall hE hCF hPar htemperedMember T gc hb g n Tw hTw M r i v h hv c with ⟨Y, -, h1, -⟩ | h0
    · exact ⟨Y t, h1 t⟩
    · exact ⟨0, h0 t 0⟩
  · have he : familyEpsilonPart T gc g n r Tw M i v c =
        fun t => if hy : ∃ y, EpsPartS T gc g n r Tw i M v h c t y then hy.choose else 1 := by
      funext t; simp only [familyEpsilonPart, dif_pos h]
    rw [he]
    rcases epsilonParts_unique_or_forall hE hCF hPar htemperedMember T gc hb g n Tw hTw M r i v h hv c with ⟨Y, hY, h1, h2⟩ | h0
    · exact cont_uniq (fun t y => EpsPartS T gc g n r Tw i M v h c t y) 1 Y hY h1 h2
    · exact continuous_dite_choose_of_forall (fun t y => EpsPartS T gc g n r Tw i M v h c t y) 1 h0
end core

theorem epsilon_ramified_of_epsilon_parameters (hE : EpsParT) : EpsOnS9 := by
  intro hLLC hPrem hPar hGam htemperedMember k _ _ k' L K _ _ hS T gc hb g R
  refine ⟨0, fun n _ O => ⟨0, fun M₀ _ => ⟨0, fun κ _ Tw hTw S M _ _ _ r _ => ?_⟩⟩⟩
  exact core hE hPrem.1.compF hPar htemperedMember T gc hb g n Tw hTw M r
end ArtinGaloisProofs.RamifiedPlacesEpsilonPart
