import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TransportDefs
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.LevelDecomposition.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count

theorem padicFormsFromClassical_holds : PadicFormsFromClassical := by
  intro k _ _ n unr so p _ ι κ l M i w₁ W₀ N₀ σ₀ hC h₁ hDec G P m m' hmm θ hθ f hf
  let _ := UnitaryBaseChange.DefiniteFrameBoxes.dS (↥k) n
  have _ := UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra (↥k) n
  have hn := hC.1
  have hcp := hC.2.2.2.2.2.1 w₁ hC.2.2.2.2.2.2.1
  have hj1 : ∀ x w, w ≠ w₁ → w ≠ UnitaryLift.cP w₁ → UnitaryBaseChange.prW w (G.j x).1 = 1 := by
    intro x w a b
    rw [G.hj]
    exact (hDec k n unr so w₁ h₁ hn hcp).2.1 x w a b
  have hdec := ArtinAllFieldsProofs.LevelElementDecomposition.dec_lev _ h₁ G.j G.pr G.T G.U' G.hpr G.hT G.hU' hj1 G.D
  obtain ⟨U, hUo, hU⟩ := ArtinAllFieldsProofs.LevelElementDecomposition.lev_open _ h₁ m'
  obtain ⟨y, hy⟩ := P.onto f (fun δ hδ x => hf.1 δ hδ x) ⟨U, hUo, fun u hu x => by
    obtain ⟨hK, hL⟩ := hU u hu
    obtain ⟨h, hh, e⟩ := hdec u (fun w _ _ => hK w)
    have h2 := hf.2 _ (ArtinGaloisProofs.UnitaryCountDimensionReduction.congruenceSubgroup_antitone₅ w₁ (2 * n + 1) hmm hL) h hh x
    dsimp only at h2
    rw [hθ _ hL, map_one, one_smul, ← e] at h2
    exact h2⟩
  refine ⟨y, ⟨Submodule.mem_top, fun u hu hum => ?_⟩, hy⟩
  apply P.inj
  funext x
  obtain ⟨h, hh, e⟩ := hdec u hu
  have h2 := hf.2 _ hum h hh x
  dsimp only at h2
  rw [← e] at h2
  rw [P.right, hy, h2, LinearMap.map_smulₛₗ, hy]
  rfl

end ArtinAllFieldsProofs.EligibleFormCount.Count
