import Gln.AnabelianGeometry.Foundations.Algebra.PsiTorsion.ReductionToThreeHypotheses
import Gln.AnabelianGeometry.Foundations.Valuations.UnipotenceAtPlaces.Main

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace LatticeBoundReduced

theorem lattice_absorption_of (hCh : NilpotenceDefinitions.IntegralLiftChoiceExists) (hA8 : ThetaNilpotence.A8P) : FrobeniusLevelData.FiniteThetaAbsorption :=
  LatticeBoundThreeInputs.lattice_absorption_of hCh hA8 PlaceResidueClaim.g1P

end LatticeBoundReduced
end Hzk
end G
end PadicSections
