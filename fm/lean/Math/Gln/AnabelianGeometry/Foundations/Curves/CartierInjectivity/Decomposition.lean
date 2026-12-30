import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.Statements

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

theorem BOrdDecP_main : KummerPowerBasisCoordinates := by
  intro l k F E _ _ _ _ _ _ _ _ _ hl _ _ _ c w
  have hfin : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [c.deg]; exact hl.pos)
  have hint : IsIntegral F c.y := IsIntegral.of_finite F c.y
  have hw : w ∈ Algebra.adjoin F {c.y} := by rw [c.gen]; trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hw
  obtain ⟨p, rfl⟩ := hw
  have hm := minpoly.monic hint
  have hle : (minpoly F c.y).natDegree ≤ l := c.deg ▸ minpoly.natDegree_le c.y
  have hpos : 0 < (minpoly F c.y).natDegree := minpoly.natDegree_pos hint
  have hne1 : minpoly F c.y ≠ 1 := by
    intro h; rw [h, Polynomial.natDegree_one] at hpos; exact lt_irrefl _ hpos
  have hdeg : (p %ₘ minpoly F c.y).natDegree < l :=
    lt_of_lt_of_le (Polynomial.natDegree_modByMonic_lt p hm hne1) hle
  refine ⟨fun j => (p %ₘ minpoly F c.y).coeff j, ?_⟩
  change Polynomial.aeval c.y p = _
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval F c.y),
    Polynomial.aeval_eq_sum_range' hdeg]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def]

end G
end PadicSections
