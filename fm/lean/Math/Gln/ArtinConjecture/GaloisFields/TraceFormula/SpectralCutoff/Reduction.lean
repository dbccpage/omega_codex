import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralCutoff.Boundedness
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralCutoff.RankGap
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralCutoff.Mass
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_fin5z
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.Fz

theorem assemble (pG : PGam) (pW : PW) (pM : PMass) (pK : PartsDef23) (pB : PBdd) (pT : PTU) :
    ArtinGalois.BaseChangeLemmaOfInputs.NFin5Z := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.NFin5Z
  intro hA hP k k' L K _ _ _ _ hS T hb A hA1
  have hH : Hyp := ⟨hA, hP⟩
  let gc₀ : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants := ⟨0, 0, fun _ => 0, ∅, 0, 0⟩
  obtain ⟨η, hη, Cg, n₀, hgeo⟩ := hA.geo k k' L K hS T gc₀ hb (2 * A + 1)
  obtain ⟨C₁, hC₁, n₁, hk⟩ := pK hH k k' L K hS T hb gc₀ A hA1 η hη Cg
  obtain ⟨C₀, hC₀, hw⟩ := pW hH k k' L K hS T hb A hA1 C₁ hC₁
  refine ⟨C₁, hC₁, C₀, hC₀, fun C hC => ?_⟩
  obtain ⟨N₁, hw⟩ := hw C hC
  refine ⟨max N₁ (2 * max n₀ (max n₁ 1) + 1), fun n hn => ?_⟩
  have hnN : N₁ ≤ 2 * n + 1 := le_trans (le_max_left _ _) hn
  have hn' : 2 * max n₀ (max n₁ 1) + 1 ≤ 2 * n + 1 := le_trans (le_max_right _ _) hn
  have hn0 : n₀ ≤ n := by omega
  have hn1 : n₁ ≤ n := by omega
  have h1n : 1 ≤ n := by omega
  obtain ⟨O, M₁, hg⟩ := hgeo n hn0
  obtain ⟨M₂, hk⟩ := hk n hn1 O
  obtain ⟨g₁, hg⟩ := hg (max (max M₁ M₂) (2 * |O| + 2)) (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨g₂, hk⟩ := hk (max (max M₁ M₂) (2 * |O| + 2)) (le_trans (le_max_right _ _) (le_max_left _ _))
  refine ⟨max g₁ g₂, fun Tw gc hN hgap => ?_⟩
  obtain ⟨G, hsp, hms, hL⟩ := hg Tw hN (le_trans (le_max_left _ _) hgap)
  obtain ⟨m, hpos, hlow, hmass, hreal⟩ :=
    pM hH k k' L K hS T hb gc₀ n O _ h1n (le_max_right _ _) Tw hN G hsp hms
  obtain ⟨hhol, hbd, hcj⟩ := hw n hnN Tw gc m hN
  obtain ⟨g1, g2, g3, g4⟩ := pG k k' L K hS T Tw n gc (Dom T Tw n gc m) ⟨A, C₁, C⟩
  have hkuz : PartsDef11 (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)) ⟨A, C₁, C⟩ := by
    by_cases hT : PartsDef37 Tw
    · exact hk Tw hN (le_trans (le_max_right _ _) hgap) (pT k Tw hT) hT G hsp hL m (hreal hT) gc C
    · exact pB k k' L K hS T Tw n gc _ _ hT
  exact ⟨Dom T Tw n gc m, ⟨hpos, hhol, hbd, hcj, g1, g2, g3, g4, hkuz⟩, hlow, fun hU => hmass hU gc⟩

theorem nFin5Z_of (pC : PCut) (pS : PShift) : ArtinGalois.BaseChangeLemmaOfInputs.NFin5Z :=
  assemble pGam pW pMass (kuznetsov_of_cut_shift pC pS) pBdd pTU
end ArtinGaloisProofs.a12_fin5z
