import Gln.AbelianVarieties.ThetaFunctions.Galois.TorsionDefs

namespace AnalyticThetaSeries.K

open Complex ComplexConjugate
open Five

theorem mem_range_of_isAlgebraic_rat (e : Qb →+* ℂ) {x : ℂ} (h : IsAlgebraic ℚ x) : ∃ y, e y = x := by
  let _ : Algebra Qb ℂ := e.toAlgebra
  have : IsScalarTower ℚ Qb ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have h1 : IsIntegral Qb x := (h.tower_top Qb).isIntegral
  exact minpoly.mem_range_of_degree_eq_one Qb x
    (IsAlgClosed.degree_eq_one_of_irreducible Qb (minpoly.irreducible h1))

end AnalyticThetaSeries.K
