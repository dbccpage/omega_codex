import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TransportDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EigenvectorForwardTransfer
open NumberField ArtinAllFieldsProofs.EligibleFormCount.Count
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

theorem forwardTransport_holds : ForwardPadicTransport := by
  intro k _ _ n unr so p _ ι κ l M i w₁ W₀ N₀ σ₀ hctx h₁ hdec G P m θ y hy
  obtain ⟨hn, -, -, -, -, hsplit, hp₁, -⟩ := hctx
  obtain ⟨hd1, hd2, -⟩ := hdec k n unr so w₁ h₁ hn (hsplit w₁ hp₁)
  refine ⟨fun δ hδ x => P.left y δ hδ x, fun v hv u' hu' x => ?_⟩
  obtain ⟨hu'T, hu'K⟩ := (G.hU' u').mp hu'
  have h1 : UnitaryBaseChange.prW w₁ u'.1 = 1 := ((G.hT u').mp hu'T).1
  have hgl : (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).gl h₁ (UnitaryBaseChange.prW w₁ (G.j v * u').1) = v := by
    simpa [h1, G.hj] using hd1 v
  have hK : ∀ w, w ≠ w₁ → w ≠ UnitaryLift.cP w₁ → UnitaryBaseChange.prW w (G.j v * u').1 ∈ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).K w := by
    intro w hw hw'
    simpa [G.hj, hd2 v w hw hw'] using hu'K w
  have h := hy.2 (G.j v * u') hK (hgl.symm ▸ hv)
  rw [hgl] at h
  rw [← P.right y (G.j v * u') x, h, map_smulₛₗ]
  rfl


end ArtinAllFieldsProofs.EigenvectorForwardTransfer
