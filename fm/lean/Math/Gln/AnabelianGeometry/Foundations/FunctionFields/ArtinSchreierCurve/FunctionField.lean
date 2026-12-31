import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.ArtinSchreierCurve.Algebraic

namespace PadicSections
namespace H

open PadicSections.B Polynomial

theorem artinSchreierFunctionField_isFunField : ArtinSchreierIsFunctionField := by
  classical
  intro q _ k _ _ _ _ _
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  refine ⟨⟨{ArtinSchreierBaseCoord q k, ArtinSchreierRoot q k}, ?_⟩, ⟨ArtinSchreierBaseCoord q k, transcendental_artinSchreierBaseCoord q k hq, isAlgebraic_artinSchreierFunctionField q k hq⟩, ?_⟩
  · rw [Finset.coe_insert, Finset.coe_singleton]; exact artinSchreier_adjoin_eq_top q k
  · intro a ha
    exact RingHom.mem_range.mp (minpoly.mem_range_of_degree_eq_one k a
      (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible ha.isIntegral)))

end H
end PadicSections
