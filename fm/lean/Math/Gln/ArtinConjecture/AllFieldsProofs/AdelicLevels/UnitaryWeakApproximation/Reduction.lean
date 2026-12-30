import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.UnitaryWeakApproximation.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ThetaMeasures.UnitaryWeakApproximationAtP
open NumberField
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open UnitaryBaseChange
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

theorem weakApproximation_of_nbhd_splitting_dense (hN : NbhdContainsPadicBall) (hS : AdelicSplittingAtP) (hD : RationalPointsDenseAtP) : WaP := by
  intro k _ _ n p _ hn hsp g V hV
  obtain ⟨U, hU, hUV⟩ := hN k n p V hV
  obtain ⟨γ, hγ⟩ := hD k n p hn hsp g U hU
  obtain ⟨a, b, hab, ha0, hax, hb1⟩ := hS k n p ((rationalUnitaryInclusion γ)⁻¹ * g)
  refine ⟨γ, a, b, hUV a ha0 fun w hw => ?_, hb1, ?_⟩
  · rw [hax w hw]; exact hγ w hw
  · rw [mul_assoc, ← hab, mul_inv_cancel_left]

end ThetaMeasures.UnitaryWeakApproximationAtP
