import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltedCover.FromPoints
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscPoints.Main

namespace PadicSections.G.LocalCurveModels

theorem LtL_Y0_Top_holds (hX0 : X0) (hM0 : M0) (hL0 : L0) (hL2 : L2) (hW1 : W1) (hW2 : W2)
    (hN1 : N1) (hX1 : X1) (hM2 : M2) : Y0 :=
  y0_of_pt hX0 hM0 hL0 hL2 hW2 hN1 (disc_points_class_map_holds hW1 hN1 hX1 hM2)

end PadicSections.G.LocalCurveModels
