import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaSpecialisation.CanonicalGeneratorReduction

noncomputable section

namespace PadicSections
namespace G

theorem towerRootOfUnityIsConstant_holds : TowerRootOfUnityIsConstant := by
  intro k _ _ l S x N hN hx
  letI : Algebra k (twT k (RatFunc k) (AlgebraicClosure (RatFunc k)) l S) :=
    ((algebraMap (RatFunc k) (twT k (RatFunc k) (AlgebraicClosure (RatFunc k)) l S)).comp
      (algebraMap k (RatFunc k))).toAlgebra
  have hint : IsIntegral k x := by
    refine ⟨Polynomial.X ^ N - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 (by omega), ?_⟩
    simp [hx]
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hint)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k x hdeg
  exact ⟨c, hc.symm⟩

end G
end PadicSections
