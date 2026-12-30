import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonFactors.IsomorphismInvariance
import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.ContinuityPieces
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactors.ParameterExistence
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.CentralCharacter
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EpsilonContinuity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedGammaFactor

theorem epsilonRankinSelberg_eq_of_isL (hG : ArtinGalois.AutomorphicHeckeAnalysis.GenericPointParameter.GenPt) (hP : ArtinGalois.AutomorphicHeckeAnalysis.GammaParameterIsobaric.ParIso) (hW : ArtinGalois.AutomorphicHeckeAnalysis.EpsilonContinuityPieces.GenericOfNonzeroWhittaker)
    (hE : ArtinGalois.AutomorphicHeckeAnalysis.EpsilonContinuityPieces.ExplPt) (hS : ArtinGalois.AutomorphicHeckeAnalysis.EpsilonContinuityPieces.EpsSum) {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld}
    [NumberField K] [NumberField L] (hS' : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS') (r : ℕ)
    (c : Cf (base T) r) (w : RamanujanSelberg.Pl k) (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) (N : ℕ) (τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N) (s : ℂ) :
    ∃ F : (Fin c.1 → ℝ) → ℂ, Continuous F ∧ ∀ (t : Fin c.1 → ℝ) (S : RamanujanSelberg.RealIsobaricSum k), IsPt c t S →
      ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr → ∀ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r,
        IsobaricHasFiniteParameter rr w S (rr (LocalCorrespondence.lf w) r σ) → rankinSelbergEpsilon D τ σ s = F t := by
  by_cases hL : ∃ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr
  swap
  · exact ⟨0, continuous_const, fun t S _ a ε rr h => absurd ⟨a, ε, rr, h⟩ hL⟩
  obtain ⟨a0, ε0, rr0, hL0⟩ := hL
  rcases Nat.lt_or_ge N r with hNr | hrN
  · refine ⟨fun _ => G (x := LocalCorrespondence.lf w) (fun _ _ _ => True) s, continuous_const, fun t S _ a ε rr _ σ _ => ?_⟩
    rw [eps_G]
    congr 1
    funext P Pd ε'
    exact propext ⟨fun _ => trivial, fun _ => localEquation_of_rank_lt D τ σ hNr P Pd ε'⟩
  rcases Nat.eq_zero_or_pos r with hr0 | hr0
  · subst hr0
    have hc : (c.1 : ℕ) = 0 := by have := c.1.isLt; omega
    obtain ⟨S0, hS0, hσ⟩ := ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.parEx_holds k k' L K hS' T 0 c (fun _ => 0) a0 ε0 rr0 hL0
    obtain ⟨σ0, -, -, h1, -, -⟩ := hσ w
    refine ⟨fun _ => rankinSelbergEpsilon D τ σ0 s, continuous_const, fun t S hSt a ε rr hL σ hσ' => ?_⟩
    have ht : t = fun _ => 0 := funext fun i => absurd i.isLt (by omega)
    rw [ht] at hSt
    exact eps_iso D τ (hP k k' L K hS' T 0 c _ S S0 hSt hS0 a ε rr a0 ε0 rr0 hL hL0 w σ σ0 hσ' h1) s
  by_cases hWz : ∀ W ∈ τ.Wh D.ψ, W = 0
  · refine ⟨0, continuous_const, fun t S _ a ε rr _ σ _ => ?_⟩
    exact eps_zero D τ σ hWz hrN (by omega) (ArtinGaloisProofs.a5_cc.cc_of σ) s
  have hτ : τ.Generic := by
    refine hW _ _ τ D.ψ D.cont D.ne ?_
    push Not at hWz
    exact hWz
  obtain ⟨κ, d, σa, hσa, hpt⟩ := hE hG k k' L K hS' T r c w a0 ε0 rr0 hL0
  obtain ⟨S1, V1, -, -, hV1⟩ := hpt fun _ => 0
  have hd : ∀ i, 0 < d i ∧ d i ≤ N ∧ (σa i).Generic := by
    intro i
    refine ⟨(hσa i).1, le_trans ?_ hrN, (hσa i).2⟩
    rw [hV1.1]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)
  obtain ⟨g, hg, hgeq⟩ := hS (LocalCorrespondence.lf w) a0 ε0 rr0 hL0 D N τ hτ c.1 d σa hd
  refine ⟨fun t => ∏ i, g i (s + (t i : ℂ) * κ), ?_, fun t S hSt a ε rr hL σ hσ => ?_⟩
  · exact continuous_finsetProd _ fun i _ => (hg i).comp (continuous_const.add
      ((Complex.continuous_ofReal.comp (continuous_apply i)).mul continuous_const))
  obtain ⟨S0, V, hS0, hSP, hV⟩ := hpt t
  obtain ⟨σ0, hσ0⟩ := hL0.2.2.surj (LocalCorrespondence.lf w) r V
  have hSP0 : IsobaricHasFiniteParameter rr0 w S0 (rr0 (LocalCorrespondence.lf w) r σ0) := by
    obtain ⟨U, hU, hUs⟩ := hSP
    exact ⟨U, hU, ArtinGaloisProofs.AdmissiblePointExistence.isSum_iso hUs hσ0⟩
  have hiso := hP k k' L K hS' T r c t S S0 hSt hS0 a ε rr a0 ε0 rr0 hL hL0 w σ σ0 hσ hSP0
  rw [eps_iso D τ hiso s]
  have hgen := (hG k k' L K hS' T r c t S0 hS0 a0 ε0 rr0 hL0 w σ0 hSP0).1
  exact hgeq r σ0 (fun i => (t i : ℂ) * κ) V hr0 hrN hgen hV hσ0 s

theorem main : ArtinGalois.AutomorphicHeckeAnalysis.EpsilonContinuityPieces.EpsContJ := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.EpsilonContinuityPieces.EpsContJ
  intro hG hP hW hT hE hS
  unfold ArtinGalois.AutomorphicHeckeAnalysis.EpsilonParameterInputs.EpsCont
  intro k _ _ k' L K _ _ hS' T r c w D N τ s
  obtain ⟨F, hF, hFe⟩ := epsilonRankinSelberg_eq_of_isL hG hP hW hE hS hS' T r c w D N τ s
  obtain ⟨D', τ', hDT⟩ := hT k w D N τ
  obtain ⟨F₂, hF₂, hF₂e⟩ := epsilonRankinSelberg_eq_of_isL hG hP hW hE hS hS' T r c (conjOf w) D' N τ' s
  refine ⟨F, F₂, hF, hF₂, fun t => ⟨?_, ?_⟩⟩
  · rintro ⟨S, a, ε, rr, σ, h1, h2, h3⟩
    exact ⟨S, a, ε, rr, σ, h1, h2, h3, hFe t S h1 a ε rr h2 σ h3⟩
  · rintro ⟨S, a, ε, rr, σb, σ₂, h1, h2, h3, h4⟩
    exact ⟨S, a, ε, rr, σb, σ₂, h1, h2, h3, h4, (hDT r σb σ₂ h4 s).trans (hF₂e t S h1 a ε rr h2 σb h3)⟩

end ArtinGaloisProofs.EpsilonContinuity
