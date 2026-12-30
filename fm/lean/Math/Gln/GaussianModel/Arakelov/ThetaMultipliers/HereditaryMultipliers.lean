import Gln.GaussianModel.Arakelov.ThetaMultipliers.Main
import Gln.GaussianModel.Arakelov.ThetaMultipliers.Existence.Main
import Gln.GaussianModel.Arakelov.ThetaMultipliers.Existence.UltrapowerSolutions
import Gln.GaussianModel.Cohomology.GenericBundles.CorankLimits.OppositeHardField
import Gln.GaussianModel.Varieties.Pascal.Basic

namespace Arakelov.Theta
open GaussianVarieties GaussianFoundations.Laurent

instance (R : Type) [OpField R] [Algebra Qbar R] [RamanujanBound.IsHard (lin R)] [Solvable R] : Multipliers R :=
  ⟨fun | 0 => ⟨_, Exist.exists_point R⟩ | _ + 1 => Exist.exists_tate R⟩

theorem multipliers [Ground] : Multipliers Setting.R := inferInstance

end Arakelov.Theta
