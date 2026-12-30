import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.UnitaryWeakApproximation.Defs
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.AdelicNeighbourhoods.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ThetaMeasures.UnitaryWeakApproximationAtP
open NumberField
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open UnitaryBaseChange
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

theorem nbhdContainsPadicBall_holds : NbhdContainsPadicBall := by
  intro k _ _ n p hp V hV
  have : FiniteDimensional k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) :=
    inferInstanceAs (FiniteDimensional k (Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) k))
  obtain ⟨U, hU, h⟩ := ThetaMeasures.AdelicNeighbourhoodBox.adelicGroup_nhds_one_contains_box {w : Pl k | (p : 𝓞 k) ∈ w.asIdeal}
    (ThetaMeasures.AdelicNeighbourhoodBox.finite_over p hp.out.ne_zero) V hV
  exact ⟨U, fun w _ => hU w, fun x h1 h2 => h x h1 h2⟩

end ThetaMeasures.UnitaryWeakApproximationAtP
