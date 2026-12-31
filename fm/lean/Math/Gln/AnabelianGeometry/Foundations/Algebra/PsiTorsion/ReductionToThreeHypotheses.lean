import Gln.AnabelianGeometry.Foundations.Algebra.PsiTorsion.PowerCongruence

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace LatticeBoundThreeInputs

theorem lattice_absorption_of (hCh : NilpotenceDefinitions.IntegralLiftChoiceExists) (hA8 : ThetaNilpotence.A8P) (hG1 : ThetaUnipotentCondition.G1P) :
    FrobeniusLevelData.FiniteThetaAbsorption :=
  NilpotenceDefinitions.glue hCh (PsiIterateTorsion.tor_of hG1) (ThetaNilpotence.nil_of BaseSubringElement.a7P hA8)

end LatticeBoundThreeInputs
end Hzk
end G
end PadicSections
