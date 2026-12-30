import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.WeierstrassContinuity
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Equation
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Equivalence
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Local
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.LatticeBaseChange
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.OpenPart01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.SurjectivePart01

open UpperHalfPlane

namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem ra : WeierstrassCoordinateProperties :=
  ⟨continuousOn_wp, tendsto_wp_cocompact_of_pole, wp_eq_wp_iff, exists_not_pole_wp_eq, fun g τ hg => exists_wp_smul_eq_mul g τ hg, loc_wp_I_of_not_lat_one, loc_wp_I_of_lat_one_of_not_pole, loc_wp_I_of_pole⟩

theorem rb : ModularLambdaProperties := fun hA =>
  ⟨exists_levelTwo_smul_of_lam_wp_eq hA, isOpenMap_lam_wp hA (exists_levelTwo_smul_of_lam_wp_eq hA), exists_lambda_wp_eq hA (isOpenMap_lam_wp hA (exists_levelTwo_smul_of_lam_wp_eq hA))⟩

end PadicSections.GrothendieckTeichmullerTheory.R
