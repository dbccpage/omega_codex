import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.BranchTransfer.GridJetsNearlyInvertible
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.StablePoints.AllBranches

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Tb
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S MumfordTateTateForms.LG De
open Rc hiding C J
open TranscendenceDegreeOne.E.Cx hiding X
open MumfordTateTateForms.N (mx)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
theorem xiQ : XiQ := fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒥 _ _ _ _ _ F =>
  Mq.xi_admissible F (.of_forall fun _ _ _ _ _ _ h => Nat.cast_injective h) (Mq.quasiInvertible_of_constantCoeff (qU (.of_forall fun j => (𝒥.is j).1.map (RingHom.mapMatrix MvPowerSeries.constantCoeff))))
theorem _root_.TranscendenceDegreeOne.E.thinMapOnBranches_of_moveTrivialOffSmallPart (T : MoveTrivialOffSmallPart) : ThinMapOnBranches := thn xiQ T

end TranscendenceDegreeOne.E.Tb
