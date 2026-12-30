import Gln.AnabelianGeometry.GrothendieckTeichmuller.ModuliSpaces.ModularCovering.CoveringPart05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ModuliSpaces.ModularCovering.Fibre
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ModuliSpaces.ModularCovering.Surjective
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ModuliSpaces.ModularCovering.Connected

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology

namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem rc_cov (W : ℍ → V → ℂ) (hA : PillowcaseCoordinate W) (hB : PillowcaseLambda W) (K : Type) [Finite K] :
    IsCoveringMap (PillowcaseConfigurationMap W hA K) :=
  isCoveringMap_Wc_of_fibres W hA hB K (rc_fib W hA hB K) (rc_surj W hA hB K) (rc_conn K)

end PadicSections.GrothendieckTeichmullerTheory.R
