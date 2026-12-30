import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.InverseLimits.Part05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.InverseLimits.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.InverseLimits.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.InverseLimits.Part06
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.InverseLimits.Part02
noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory

theorem inverse_limit_statements_of_base (hB : Base) : InverseLimitAuxStatement ∧ GaugePushforward ∧ LambdaIsUnit ∧ StructureGaugeEquivalence ∧ RankOrderedLabelCondition ∧ GaugeAtArcLimit :=
  have hcf : InverseLimitAuxStatement := inverseLimitAuxStatement_of_auxProperty hB.ce
  have hpu : GaugePushforward := gaugePushforward_of_premises hcf hB.up
  ⟨hcf, hpu, lambdaIsUnit_of_base hB, gauge_structure_equiv_of hcf hpu, rankOrderedLabelCondition_of_base hB, gauge_limit_of_base hB⟩

end PadicSections.GrothendieckTeichmullerTheory
