import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RadiusOneClasses.Part02
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RadiusOneClasses.GoodChart
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RadiusOneClasses.Part01
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RadiusOneClasses.Image
noncomputable section
namespace PadicSections.G.LocalCurveModels

theorem coprimeDivisible_of_weilBound (hA0 : A0) (hM3 : M3) (hM6 : M6) (hD1 : D1) (hL0 : L0) (hL2 : L2) (hN1 : N1) (hW1 : W1) : D3 :=
  coprimeDivisible_of_goodChart (existsGoodChartAtInfinity_holds hM3 hM6) (goodChartDiscExpansion_holds hA0 hD1 hL0 hL2)
    (coprimeDivisibleGivenDiscs_of_generators hN1 imageInRadiusOneClasses_holds (generatorsDivisibleByCoprime_of_weilBound hN1 hW1))

end PadicSections.G.LocalCurveModels
