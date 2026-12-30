import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.ResidueFields

namespace PadicSections
namespace G

open B

theorem isFunField_of_finiteDimensional₃ {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L] [Algebra k M]
    [Algebra L M] [IsScalarTower k L M] [IsAlgClosed k] (hF : IsFunField k L)
    [FiniteDimensional L M] : IsFunField k M := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Algebra.EssFiniteType k L :=
      (IntermediateField.fg_top_iff (F := k) (E := L)).1 hF.1
    have h2 : Algebra.EssFiniteType L M := inferInstance
    have h3 : Algebra.EssFiniteType k M := Algebra.EssFiniteType.comp k L M
    exact (IntermediateField.fg_top_iff (F := k) (E := M)).2 h3
  · obtain ⟨x, hx, -⟩ := hF.2.1
    refine ⟨algebraMap L M x, ?_, ?_⟩
    · intro h
      apply hx
      exact (isAlgebraic_algebraMap_iff (algebraMap L M).injective).1 h
    · have htr : Algebra.trdeg k M ≤ 1 := trdeg_le_one_of_isAlgebraic hF
      have hxt : Transcendental k (algebraMap L M x) := by
        intro h
        apply hx
        exact (isAlgebraic_algebraMap_iff (algebraMap L M).injective).1 h
      have : Algebra.IsAlgebraic (Algebra.adjoin k ({algebraMap L M x} : Set M)) M :=
        ⟨fun a => isAlgebraic_adjoin_of_trdeg_le_one₂ htr hxt a⟩
      exact IntermediateField.isAlgebraic_adjoin_iff_top.2 this
  · intro a ha
    have hi := ha.isIntegral
    have hirr := minpoly.irreducible hi
    exact minpoly.mem_range_of_degree_eq_one k a (IsAlgClosed.degree_eq_one_of_irreducible k hirr)

end G
end PadicSections
