import Gln.GaussianModel.FiniteCovers.Assembly.Purity.FiniteImage
import Gln.GaussianModel.FiniteCovers.GenericPrime.Main
import Gln.GaussianModel.FiniteCovers.CostFunction.Main
import Gln.GaussianModel.FiniteCovers.InfinitePlace.GaussianPrimes.Main

namespace FiniteCoverTheory.Join
open GaussianFoundations

instance : FiniteCoverConverse.PureIntegers where
  out {_ _ _ _ _ S _ R} i algebraic := by
    obtain ⟨d, π, -, gauss⟩ := S.exists_gauss
    obtain ⟨Z', _, q, R, rfl, ker⟩ := exists_quotient R π
    obtain ⟨_, _, _, _, P, e, classes, global, _⟩ := exists_plane i q
    obtain ⟨χ⟩ := gauss _ (.ofHom q) _ ker classes global
    rw [isAlgebraic_comap, ← e] at algebraic
    obtain ⟨R', ind⟩ := exists_induced R
    have rational {R : Rep Z'} (h : R.IsAlgebraic P.ι) :=
      (P.hasRules P.noDiffusion h fun _ => Cost.legsAreBounded_of_hasRate χ P.noDiffusion (P.noDiffusion.hasRate (C := P.M.toCurve))).isRational
    have t := P.isTamed χ P.noDiffusion (ind.isAlgebraic algebraic) ind.real
    exact weilOn_comap classes P.lie ⟨rational algebraic, ind.isIntegral t.isIntegral,
      ind.isPure (classes.isPure ind.real (rational (ind.isAlgebraic algebraic)) t.isIntegral t.isBounded t.notIsolated)⟩

end FiniteCoverTheory.Join
