import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.LowerBoundPart05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.Twist
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.UpperBound

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups

namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem centralizer_halfTurn_le_scalableLoops (hy : Hy) (rv : ForgetOuterInjectiveOnFixed) (e : El) (K : Type) [Finite K] (x : X K) (hI : x.1.1 = I)
    (hn : ∀ i, ‖x.1.2 i‖ ≤ 1 / 2) (T : G (MM K)) (hT : e.IsHalfTurnLoop 1 x T) :
    ∀ y ∈ ProfiniteFundamentalGroup (e.Wm K x), Commute y T → y ∈ e.AuxiliaryModuliSubset x :=
  centralizer_le_scalableLoops_of_le e hy x hI hn T hT (isClusterTwist_halfTurn hy e K x hI hn T hT) (scalableLoops_le_centralizer_halfTurn hy e K x hI hn T hT)

end PadicSections.GrothendieckTeichmullerTheory.R
