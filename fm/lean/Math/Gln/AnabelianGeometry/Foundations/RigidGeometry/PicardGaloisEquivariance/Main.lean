import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.FromDivisibility
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsion.OrdinaryCover

namespace PadicSections.G.LocalCurveModels

theorem picardGaloisEquivariance_of_weilBoundSetting (hC2 : C2) (hN1 : N1) (hN2 : N2) (hM9 : M9) (hW1 : W1) : K1 :=
  picardGaloisEquivariance_of_picDivisible hC2 hN1 hN2 hM9 hW1 PadicSections.K.ClTorDivP_main

end PadicSections.G.LocalCurveModels
