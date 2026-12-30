import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.ResidueFields
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevTwist.FiniteConstants

namespace PadicSections
namespace G

open B IntermediateField

theorem isFunField_algebraicClosure_of_finiteDimensional₂ {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L] [Algebra k M]
    [Algebra L M] [IsScalarTower k L M] (hF : IsFunField k L) [FiniteDimensional L M] :
    IsFunField (algebraicClosure k M) M := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Algebra.EssFiniteType k L :=
      (IntermediateField.fg_top_iff (F := k) (E := L)).1 hF.1
    have h2 : Algebra.EssFiniteType L M := inferInstance
    have h3 : Algebra.EssFiniteType k M := Algebra.EssFiniteType.comp k L M
    have h4 : Algebra.EssFiniteType (algebraicClosure k M) M :=
      Algebra.EssFiniteType.of_comp k (algebraicClosure k M) M
    exact (IntermediateField.fg_top_iff (F := algebraicClosure k M) (E := M)).2 h4
  · obtain ⟨x, hx, -⟩ := hF.2.1
    have hxt : Transcendental k (algebraMap L M x) := by
      intro h
      apply hx
      exact (isAlgebraic_algebraMap_iff (algebraMap L M).injective).1 h
    have hxt' : Transcendental (algebraicClosure k M) (algebraMap L M x) :=
      (Algebra.IsAlgebraic.transcendental_iff k (algebraicClosure k M)).1 hxt
    refine ⟨algebraMap L M x, hxt', ?_⟩
    have htr : Algebra.trdeg k M ≤ 1 := trdeg_le_one_of_isAlgebraic hF
    have htr' : Algebra.trdeg (algebraicClosure k M) M ≤ 1 := by
      have h := trdeg_add_eq k (algebraicClosure k M) (A := M)
      rw [trdeg_eq_zero (R := k) (A := algebraicClosure k M), zero_add] at h
      rw [h]; exact htr
    have : Algebra.IsAlgebraic
        (Algebra.adjoin (algebraicClosure k M) ({algebraMap L M x} : Set M)) M :=
      ⟨fun a => isAlgebraic_adjoin_of_trdeg_le_one₂ htr' hxt' a⟩
    exact IntermediateField.isAlgebraic_adjoin_iff_top.2 this
  · intro a ha
    have hk : IsAlgebraic k a := ha.restrictScalars k
    exact ⟨⟨a, mem_algebraicClosure_iff.2 hk⟩, rfl⟩

theorem finite_algebraicClosure_of_isFunField {k L M : Type} [Field k] [Finite k] [Field L] [Field M] [Algebra k L]
    [Algebra k M] [Algebra L M] [IsScalarTower k L M] (hF : IsFunField k L) [FiniteDimensional L M] :
    Finite (algebraicClosure k M) :=
  ConstantFieldFinite.const_finite (E := L) hF.2.2

end G
end PadicSections
