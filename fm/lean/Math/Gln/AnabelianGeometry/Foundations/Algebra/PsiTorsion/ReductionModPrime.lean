import Gln.AnabelianGeometry.Foundations.Algebra.PsiTorsion.ReductionToTwoHypotheses
import Gln.AnabelianGeometry.Foundations.Curves.IntegralClosureLift.Main

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace LatticeBoundFromModPrimeStep

theorem lattice_absorption_of (hA8 : ThetaNilpotence.A8P) : FrobeniusLevelData.FiniteThetaAbsorption :=
  LatticeBoundReduced.lattice_absorption_of chEx_holds₂ hA8

end LatticeBoundFromModPrimeStep
end Hzk
end G
end PadicSections
