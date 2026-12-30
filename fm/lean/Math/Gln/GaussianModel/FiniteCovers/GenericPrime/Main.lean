import Gln.GaussianModel.FiniteCovers.GenericPrime.IntegralTraces
import Gln.GaussianModel.FiniteCovers.GenericPrime.TwistedFlags.Main
import Gln.GaussianModel.FiniteCovers.GenericPrime.Marks.Main
import Gln.GaussianModel.FiniteCovers.GenericPrime.TwistedTests.Main
import Gln.GaussianModel.FiniteCovers.CostFunction.Main

namespace FiniteCoverTheory
open GaussianFoundations Generic Filter
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {R : Rep Z}

theorem Plane.isTamed (P : Plane L Z) [P.HasInfinity] (χ : P.Gauss) (noDiffusion : HasNoDiffusionPart P.energy P.ι) (algebraic : R.IsAlgebraic P.ι)
    (real : R.IsReal) : IsTamed R P.toLocal := by
  have rate : HasRate P.D P.θ := HasNoDiffusionPart.hasRate (C := P.M.toCurve) noDiffusion
  have cheap (_ : R.a ≠ 0) := Cost.legsAreBounded_of_hasRate χ noDiffusion rate
  rcases R.a.eq_zero_or_pos with a | a
  · refine P.isTamed_of_integral noDiffusion algebraic cheap real (P.eventually_good.mono fun p g => ?_)
    rw [Rep.tr, Matrix.trace_eq_sum_roots_charpoly]
    exact .multiset_sum ((P.hasRules noDiffusion algebraic cheap).isIntegral a p g _ (Local.isPower_of_isConj (.refl _)))
  refine (em _).elim (isTamed_of_zero _ real) fun ne => ?_
  obtain ⟨X, M, S, E, _, ea, e, ef, es, f, field, descends⟩ := exists_setting P noDiffusion algebraic cheap ne
  obtain ⟨T, -⟩ := Cost.exists_target χ noDiffusion rate
  have := Fact.mk X.disjoint.subset_compl_right
  exact e ▸ Generic.isTamed real f field descends
    (twisted X (marksTwist T X.G X.polynomial (ea ▸ a)) (testFunctionsTwist_of_isPolynomial T X.G X.polynomial (ea ▸ a)) M e ef es)

end FiniteCoverTheory
