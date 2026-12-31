import Gln.GaussianModel.RationalPoints.Curves.Example
import Gln.GaussianModel.Arakelov.Spectrum.Points.HardSubspaces.FlagsAndThetaCode
import Gln.GaussianModel.Arakelov.Spectrum.Points.HardSubspaces.HardFlags
import Gln.GaussianModel.MaassForms.HardSubspace.Cost.Main
import Gln.GaussianModel.MaassForms.HardSubspace.Volume.Main
import Gln.GaussianModel.MaassForms.HardSubspace.NeutralFlag.Main
import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.Main
import Gln.GaussianModel.MaassForms.HardSubspace.Conditioning.Main

namespace GaussianFoundations.Points

theorem exists_hard : ∃ (L : Lin) (_ : World L), Integers.Large L ∧ Nonempty (Integers.Theta L) ∧
    (∀ (n : ℕ) (x : L.M), n ≠ 0 → n • x = 0 → x = 0) ∧ Hard L :=
  let ⟨_, p, _, L, w, large, Θ, free, h⟩ := Hardness.exists_large_theta_hasChains
  ⟨L, w, large, Θ, free, h.hard p fun v e => free 2 v two_ne_zero ((two_nsmul v).trans e)⟩

theorem hardExampleExists : HardExampleExists :=
  let ⟨L, w, _, ⟨Θ⟩, free, h⟩ := exists_hard; ⟨L, w, isExample Θ free, h⟩

end GaussianFoundations.Points
