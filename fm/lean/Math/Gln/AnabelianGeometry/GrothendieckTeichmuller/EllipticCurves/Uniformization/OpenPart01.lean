import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.OpenPart02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Holomorphic

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology

namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem isOpenMap_lam_wp (hA : PillowcaseCoordinate wp) (hinj : ∀ τ τ', lam wp τ = lam wp τ' → ∃ g, G2 g ∧ τ' = g • τ) :
    IsOpenMap (lam wp) :=
  isOpenMap_lam_wp_of_differentiableOn hA hinj differentiableOn_wp_ofComplex

end PadicSections.GrothendieckTeichmullerTheory.R
