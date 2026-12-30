import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

namespace PadicSections
namespace G
namespace FunctionFieldOfFiniteExtension

open IntermediateField

theorem funField_of_finite {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L]
    [Algebra k M] [Algebra L M] [IsScalarTower k L M] [FiniteDimensional L M] (hk : IsAlgClosed k)
    (hL : B.IsFunField k L) (t : L) (ht : Transcendental k t)
    (hfd : FiniteDimensional (adjoin k {algebraMap L M t}) M) : B.IsFunField k M := by
  refine ⟨?_, ⟨algebraMap L M t, ?_, ?_⟩, ?_⟩
  · have : Algebra.EssFiniteType k L := IntermediateField.fg_top_iff.1 hL.1
    have : Algebra.EssFiniteType k M := Algebra.EssFiniteType.comp k L M
    exact IntermediateField.fg_top_iff.2 this
  · exact (transcendental_algebraMap_iff (algebraMap L M).injective).2 ht
  · exact Algebra.IsAlgebraic.of_finite _ _
  · intro a ha
    have hi : IsIntegral k a := ha.isIntegral
    exact minpoly.mem_range_of_degree_eq_one k a
      (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi))

end FunctionFieldOfFiniteExtension
end G
end PadicSections
