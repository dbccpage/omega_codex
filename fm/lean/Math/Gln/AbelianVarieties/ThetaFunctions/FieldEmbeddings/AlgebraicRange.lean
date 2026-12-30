import Gln.AbelianVarieties.ThetaFunctions.Galois.TorsionDefs

namespace AnalyticThetaSeries.K

open Complex ComplexConjugate
open Five
variable {κ N : ℕ}
variable {J : Type} [Fintype J] {d : J → Type} [∀ j, Fintype (d j)] {φ : ∀ j, ℂ → d j → ℂ}
namespace AlgebraicRange

theorem mem_range (ι : Qb →+* ℂ) {x : ℂ} (h : IsAlgebraic ℚ x) : ∃ y, ι y = x := by
  obtain ⟨p, p0, hp⟩ := h
  refine (IsAlgClosed.splits (p.map (algebraMap ℚ Qb))).mem_range_of_isRoot
    (Polynomial.map_ne_zero p0) ?_
  rwa [Polynomial.map_map, Subsingleton.elim (ι.comp _) (algebraMap ℚ ℂ), Polynomial.IsRoot,
    Polynomial.eval_map_algebraMap]

end AlgebraicRange

open AlgebraicRange
end AnalyticThetaSeries.K
