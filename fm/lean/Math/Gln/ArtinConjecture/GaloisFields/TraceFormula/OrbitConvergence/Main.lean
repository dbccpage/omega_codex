import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.UniformThetaBounds
import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitConvergence.HeckeWordIntegrable
set_option autoImplicit false
open NumberField Matrix MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.OrbitalConvergence
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.AutomorphicAnalyticInputs

theorem main : ArtinGalois.AutomorphicHeckeAnalysis.Sq.ThetaConvergenceOfInputs := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Sq.ThetaConvergenceOfInputs
  intro hCen hConj hIn hSubgroupTreeOfCharts hSat hFam hThU
  have hU := hThU hIn hSubgroupTreeOfCharts hSat hFam
  refine ⟨fun _ _ _ _ => ?_, ?_⟩
  · intro k _ _ k' L K _ _ hS T gc hB g n O hn
    obtain ⟨κ₁, h1⟩ := hU k k' L K hS T gc hB g n O hn
    obtain ⟨κ₂, h2⟩ := hCen k k' L K hS T gc hB g n O hn
    refine ⟨max κ₁ κ₂, fun κ hκ Tw hTw S t _ i => ?_⟩
    have h0 : IsSupportedOffS T Tw n gc 0 := fun p hp => by simp at hp
    obtain ⟨hc1, hm⟩ := h1 κ (le_of_max_le_left hκ) Tw hTw S i 0 h0
    have descentField1 := (h2 κ (le_of_max_le_right hκ) Tw hTw S i).2
    have H : Hyp g (2 * n + 1) (S.Φ i 0) :=
      { pos := by omega
        cont := hc1
        maj := fun C hC => hm [] C hC
        cen := fun s z hs hz => descentField1 0 s z h0 hs hz
        hc := (hConj k g.c g.hc).1
        hconj := g.hc }
    exact ⟨fun z => (summable_norm_orbit H z).of_norm, fun l _ => word_int H t l t⟩
  · intro k _ _ k' L K _ _ hS T gc hB g n O hn
    obtain ⟨κ₁, h1⟩ := hU k k' L K hS T gc hB g n O hn
    obtain ⟨κ₂, h2⟩ := hCen k k' L K hS T gc hB g n O hn
    refine ⟨max κ₁ κ₂, fun κ hκ Tw hTw S i μ hμ => ?_⟩
    obtain ⟨hc1, hm⟩ := h1 κ (le_of_max_le_left hκ) Tw hTw S i μ hμ
    have descentField1 := (h2 κ (le_of_max_le_right hκ) Tw hTw S i).2
    have H : Hyp g (2 * n + 1) (S.Φ i μ) :=
      { pos := by omega
        cont := hc1
        maj := fun C hC => hm [] C hC
        cen := fun s z hs hz => descentField1 μ s z hμ hs hz
        hc := (hConj k g.c g.hc).1
        hconj := g.hc }
    exact orbitSum_converges H

end ArtinGaloisProofs.OrbitalConvergence

theorem ArtinGalois.AutomorphicHeckeAnalysis.Sq.xConv_holds : ArtinGalois.AutomorphicHeckeAnalysis.Sq.ThetaConvergenceOfInputs := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Sq.ThetaConvergenceOfInputs
  exact ArtinGaloisProofs.OrbitalConvergence.main
