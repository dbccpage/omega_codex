import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.SurjectivePart02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Permutation
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.CuspLimit

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology

namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem exists_lambda_wp_eq (hA : PillowcaseCoordinate wp) (hopen : IsOpenMap (lam wp)) (c : ℂ) (h0 : c ≠ 0) (h1 : c ≠ 1) :
    ∃ τ, lam wp τ = c := exists_lambda_eq_of_tendsto hA hopen exists_perm_wp_smul_halfPeriod tendsto_lam_wp_one c h0 h1

end PadicSections.GrothendieckTeichmullerTheory.R
