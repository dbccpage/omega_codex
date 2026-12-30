import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

namespace PadicSections
namespace V

open B

theorem isAlgebraicOverPrimeField_algebraicClosure_for_weil (k : Type) [Field k] [NumberField k] : IsAlgebraicOverPrimeField (AlgebraicClosure k) := by
  refine Or.inl ⟨inferInstance, fun x => ?_⟩
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure k) :=
    Algebra.IsAlgebraic.trans ℚ k (AlgebraicClosure k)
  have hq : IsAlgebraic ℚ x := Algebra.IsAlgebraic.isAlgebraic x
  have hz : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ (AlgebraicClosure k)).2 hq
  obtain ⟨y, hy0, hy⟩ := hz.exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, ?_⟩
  rcases Int.natAbs_eq y with h | h
  · have e : ((y.natAbs : ℕ) : AlgebraicClosure k) * x = y • x := by
      conv_rhs => rw [h]
      rw [zsmul_eq_mul, Int.cast_natCast]
    rw [e]; exact hy
  · have e : ((y.natAbs : ℕ) : AlgebraicClosure k) * x = -(y • x) := by
      conv_rhs => rw [h]
      rw [zsmul_eq_mul, Int.cast_neg, Int.cast_natCast, neg_mul, neg_neg]
    rw [e]; exact hy.neg

theorem isConstantFieldExtension_refl_for_weil (K F : Type) [Field K] [Field F] [Algebra K F] : IsConstantFieldExtension K F K F := by
  refine ⟨?_, fun s h => h⟩
  rw [eq_top_iff]
  intro x _
  exact IntermediateField.subset_adjoin K _ ⟨x, rfl⟩

end V
end PadicSections
