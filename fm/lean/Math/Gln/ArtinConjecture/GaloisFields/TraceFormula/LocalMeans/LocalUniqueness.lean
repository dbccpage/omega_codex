import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalMeans.Existence
import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalMeans.ReducedDenominator
import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.Uniqueness
import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.UniquenessFixedParameters
import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.LocalIdentityProductLimit
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_norm7
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanNormalisation ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniquenessFixedData ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit

section loc
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem isInertLocalMean_iff_eq_of_localValue (hLU : LocUniq') (hLo : ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.PerPlaceLocalIdentityUnitary) (hLB : ArtinGalois.BaseChangeLemmaOfInputs.LocalWhittakerBounds₂) (hLam : LamEx) (hPG : ParGen)
    (hGP : GamPar) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (g : GlobalChoices k) (n r : ℕ) (hr0 : 0 < r) (hrn : 2 * r < 2 * n + 1) (M : ℝ)
    (v : (places k).V) (D : FiniteLocalData g n) (h : ¬ (places k).split v)
    (hTU : ∀ ω, (g.Qi v h).Test ω (D.Φi v h) → IsUnitaryCharacter₂ ω) (c : Cf (base T) r) (t : Fin c.1 → ℝ) (y : ℂ)
    (hy : InertMeanContinuesTo T g n r M v D h c t y) (m : ℂ) : IsInertLocalMean T g n r M v D h c t m ↔ m = y := by
  have hq : 1 < (g.Qi v h).x.q := NumberField.HeightOneSpectrum.one_lt_absNorm (g.Qi v h).x.v
  obtain ⟨I, hA, U, G, hUo, hUc, hM, hG, hGM, C, hC⟩ := hy
  obtain ⟨S₀, hS₀, a₀, ε₀, rr₀, hL₀, σ₀, hσ₀, ω₀, E₀, hT₀, hU₀, hI⟩ := hA
  obtain ⟨hg₀, he₀, hc₀⟩ := (hPG k k' L K hS T r c t S₀ hS₀ a₀ ε₀ rr₀ hL₀ (g.Qi v h).w).1 σ₀ hσ₀
  have hLUv := (hLU hLo hLB hLam k g n r v hr0 hrn a₀ ε₀ rr₀ hL₀).1 h σ₀ hg₀ he₀ hc₀ (D.Φi v h)
  constructor
  · intro hm
    obtain ⟨⟨ha, hb, hb0, C', hrel⟩, -⟩ := hLUv ω₀ ω₀ E₀ E₀ hT₀ (hTU ω₀ hT₀) hU₀ hT₀ (hTU ω₀ hT₀) hU₀
    subst hI
    have hrelG : ∀ s : ℂ, s.re < min C C' → G s * hb.eval (((g.Qi v h).x.q : ℂ) ^ (-s)) =
        ha.eval (((g.Qi v h).x.q : ℂ) ^ (-s)) := fun s hs => by
      rw [← (hC s (lt_of_lt_of_le hs (min_le_left _ _))).2]; exact hrel s (lt_of_lt_of_le hs (min_le_right _ _))
    obtain ⟨a₀', b₀, hb₀0, hb₀X, ha₀X, C'', hr⟩ := reduce hq M hUo hUc hM hG C (fun s hs => (hC s hs).1) ha hb hb0 _ hrelG
    have := hm S₀ hS₀ a₀ ε₀ rr₀ hL₀ σ₀ hσ₀ ω₀ E₀ hT₀ hU₀ a₀' b₀ hb₀0 ⟨min C C'', fun s hs => by
      have e := (hC s (lt_of_lt_of_le hs (min_le_left _ _))).2
      dsimp only at e
      rw [e]; exact hr s (lt_of_lt_of_le hs (min_le_right _ _))⟩
    rw [ha₀X, hGM] at this
    exact mul_right_cancel₀ hb₀X this
  · rintro rfl
    intro S hSp a ε rr hL σ' hσ ω E hT hUn ha hb hb0 hrel'
    obtain ⟨C', hrel'⟩ := hrel'
    have hgp := (hGP k k' L K hS T r c t S₀ S hS₀ hSp a₀ ε₀ rr₀ a ε rr hL₀ hL (g.Qi v h).w).1 σ₀ σ' hσ₀ hσ
    obtain ⟨-, C₁, heq⟩ := hLUv ω₀ ω E₀ E hT₀ (hTU ω₀ hT₀) hU₀ hT (hTU ω hT) hUn
    subst hI
    have hrelG : ∀ s : ℂ, s.re < min C (min C₁ C') → G s * hb.eval (((g.Qi v h).x.q : ℂ) ^ (-s)) =
        ha.eval (((g.Qi v h).x.q : ℂ) ^ (-s)) := fun s hs => by
      have h1 : s.re < C := lt_of_lt_of_le hs (min_le_left _ _)
      have h2 : s.re < C₁ := lt_of_lt_of_le hs ((min_le_right _ _).trans (min_le_left _ _))
      have h3 : s.re < C' := lt_of_lt_of_le hs ((min_le_right _ _).trans (min_le_right _ _))
      have e1 := (hC s h1).2
      dsimp only at e1
      have e3 := hrel' s h3
      simp_rw [← hgp] at e3
      rw [← e1, heq s h2]; exact e3
    have := eqOn_G hq hUo hUc hG C (fun s hs => (hC s hs).1) ha hb _ hrelG (M : ℂ) hM
    rw [hGM] at this; exact this

theorem isSplitLocalMean_iff_eq_of_localValue (hLU : LocUniq') (hLo : ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.PerPlaceLocalIdentityUnitary) (hLB : ArtinGalois.BaseChangeLemmaOfInputs.LocalWhittakerBounds₂) (hLam : LamEx) (hPG : ParGen)
    (hGP : GamPar) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (g : GlobalChoices k) (n r : ℕ) (hr0 : 0 < r) (hrn : 2 * r < 2 * n + 1) (M : ℝ)
    (v : (places k).V) (D : FiniteLocalData g n) (h : (places k).split v)
    (hTU : ∀ ω, (g.Qs v h).Test ω (D.Φs v h) → IsUnitaryCharacter₂ ω) (c : Cf (base T) r) (t : Fin c.1 → ℝ) (y : ℂ)
    (hy : SplitMeanContinuesTo T g n r M v D h c t y) (m : ℂ) : IsSplitLocalMean T g n r M v D h c t m ↔ m = y := by
  have hq : 1 < (g.Qs v h).x.q := NumberField.HeightOneSpectrum.one_lt_absNorm (g.Qs v h).x.v
  obtain ⟨I, hA, U, G, hUo, hUc, hM, hG, hGM, C, hC⟩ := hy
  obtain ⟨S₀, hS₀, a₀, ε₀, rr₀, hL₀, σ₁, σb, σ₂, h1₀, h2₀, h3₀, ω₀, E₀, hT₀, hU₀, hI⟩ := hA
  have hPGv := hPG k k' L K hS T r c t S₀ hS₀ a₀ ε₀ rr₀ hL₀ (g.Qs v h).w
  obtain ⟨hg₁, he₁, hc₁⟩ := hPGv.1 σ₁ h1₀
  obtain ⟨hg₂, he₂, hc₂⟩ := hPGv.2 σb σ₂ h2₀ h3₀
  have hLUv := (hLU hLo hLB hLam k g n r v hr0 hrn a₀ ε₀ rr₀ hL₀).2 h σ₁ σ₂ hg₁ hg₂ he₁ he₂ hc₁ hc₂ (D.Φs v h)
  constructor
  · intro hm
    obtain ⟨⟨ha, hb, hb0, C', hrel⟩, -⟩ := hLUv ω₀ ω₀ E₀ E₀ hT₀ (hTU ω₀ hT₀) hU₀ hT₀ (hTU ω₀ hT₀) hU₀
    subst hI
    have hrelG : ∀ s : ℂ, s.re < min C C' → G s * hb.eval (((g.Qs v h).x.q : ℂ) ^ (-s)) =
        ha.eval (((g.Qs v h).x.q : ℂ) ^ (-s)) := fun s hs => by
      have e1 := (hC s (lt_of_lt_of_le hs (min_le_left _ _))).2
      dsimp only at e1
      rw [← e1]; exact hrel s (lt_of_lt_of_le hs (min_le_right _ _))
    obtain ⟨a₀', b₀, hb₀0, hb₀X, ha₀X, C'', hr⟩ := reduce hq M hUo hUc hM hG C (fun s hs => (hC s hs).1) ha hb hb0 _ hrelG
    have := hm S₀ hS₀ a₀ ε₀ rr₀ hL₀ σ₁ σb σ₂ h1₀ h2₀ h3₀ ω₀ E₀ hT₀ hU₀ a₀' b₀ hb₀0 ⟨min C C'', fun s hs => by
      have e := (hC s (lt_of_lt_of_le hs (min_le_left _ _))).2
      dsimp only at e
      rw [e]; exact hr s (lt_of_lt_of_le hs (min_le_right _ _))⟩
    rw [ha₀X, hGM] at this
    exact mul_right_cancel₀ hb₀X this
  · rintro rfl
    intro S hSp a ε rr hL τ₁ τb τ₂ k1 k2 k3 ω E hT hUn ha hb hb0 hrel'
    obtain ⟨C', hrel'⟩ := hrel'
    have hgpv := hGP k k' L K hS T r c t S₀ S hS₀ hSp a₀ ε₀ rr₀ a ε rr hL₀ hL (g.Qs v h).w
    have hgp1 := hgpv.1 σ₁ τ₁ h1₀ k1
    have hgp2 := hgpv.2 σb τb σ₂ τ₂ h2₀ k2 h3₀ k3
    obtain ⟨-, C₁, heq⟩ := hLUv ω₀ ω E₀ E hT₀ (hTU ω₀ hT₀) hU₀ hT (hTU ω hT) hUn
    subst hI
    have hrelG : ∀ s : ℂ, s.re < min C (min C₁ C') → G s * hb.eval (((g.Qs v h).x.q : ℂ) ^ (-s)) =
        ha.eval (((g.Qs v h).x.q : ℂ) ^ (-s)) := fun s hs => by
      have h1 : s.re < C := lt_of_lt_of_le hs (min_le_left _ _)
      have h2 : s.re < C₁ := lt_of_lt_of_le hs ((min_le_right _ _).trans (min_le_left _ _))
      have h3 : s.re < C' := lt_of_lt_of_le hs ((min_le_right _ _).trans (min_le_right _ _))
      have e1 := (hC s h1).2
      dsimp only at e1
      have e3 := hrel' s h3
      simp_rw [← hgp1, ← hgp2] at e3
      rw [← e1, heq s h2]; exact e3
    have := eqOn_G hq hUo hUc hG C (fun s hs => (hC s hs).1) ha hb _ hrelG (M : ℂ) hM
    rw [hGM] at this; exact this
end loc
end ArtinGaloisProofs.a12_l7n_norm7
