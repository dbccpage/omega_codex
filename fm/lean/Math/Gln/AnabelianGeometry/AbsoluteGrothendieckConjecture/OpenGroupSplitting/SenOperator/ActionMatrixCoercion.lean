import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.OpenAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.FreeRankOneModule.TaylorCoefficientAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.LevelDefs

noncomputable section

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.O

open AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology

variable {p : ℕ} [hp : Fact p.Prime]

section Mat

variable {h : ℕ} (act : OpenInertiaAction p h)

variable {act}

theorem inertiaCongruenceLevelSet_mat_coe
    (hA : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1)
    (σ : padicInertiaSubgroup p) (i j : Fin h) :
    PadicInt.Coe.ringHom (openActionMatrixEntry p act σ i j) = act σ (Pi.single i 1) j :=
  (congrArg PadicInt.Coe.ringHom
    (dif_pos (hA σ _ (congruenceLevelSet_single_le i) j) :
      openActionMatrixEntry p act σ i j = ⟨act σ (Pi.single i 1) j, hA σ _ (congruenceLevelSet_single_le i) j⟩)).trans rfl

end Mat

end AbsoluteGrothendieck.SenSplittingMarkedGroup.O
