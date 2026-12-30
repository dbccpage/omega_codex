import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrixLemmas.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.Twist
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.UpperBound
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.LowerBoundPart01

namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem uniformizationMainFact_of (hy : Hy) (rv : ForgetOuterInjectiveOnFixed) : UniformizationMainFact := fun e K _ x hI hn =>
  ⟨exists_halfTurn e K x hI hn, fun T hT => ⟨isClusterTwist_halfTurn hy e K x hI hn T hT,
    Set.ext fun y => ⟨fun h => scalableLoops_le_centralizer_halfTurn hy e K x hI hn T hT y h,
      fun h => centralizer_halfTurn_le_scalableLoops hy rv e K x hI hn T hT y h.1 h.2⟩⟩⟩

end PadicSections.GrothendieckTeichmullerTheory.R
