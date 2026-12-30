import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorOfNorm.ResidueDegrees

namespace PadicSections
namespace G

open PadicSections.H PadicSections.B IsDedekindDomain

section

variable {k F' F : Type} [Field k] [Finite k] [Field F'] [Field F] [Algebra k F'] [Algebra k F]
  [Algebra F' F] [IsScalarTower k F' F] [FiniteDimensional F' F] [Algebra.IsSeparable F' F]
  [Fact (IsFunField k F')]

attribute [local instance 10] PlaceRingAlgebra₂
attribute [local instance] place_isScalarTower place_isDiscreteValuationRing

theorem isDivOf_algebraNorm (hU : ∀ Q : HPlace k F, ∃ t : F, IsUnif Q t) (b : F) (hb : b ≠ 0)
    (D : HDiv k F) (hD : IsDivOf k F b D) :
    IsDivOf k F' (Algebra.norm F' b) (D.sum fun Q n =>
      Finsupp.single (LNormA_res (F' := F') Q) (n * (RelativeResidueDegree (F' := F') (k := k) Q : ℤ))) := by
  classical
  intro V t ht
  rw [valuation_norm_eq_pow_sum_residueDegree V hU ht b hb D hD]
  congr 1
  rw [Finsupp.sum_apply]
  unfold Finsupp.sum
  apply Finset.sum_congr rfl
  intro Q _
  dsimp only
  rw [Finsupp.single_apply]
  by_cases h : LNormA_res (F' := F') Q = V
  · subst h
    rw [if_pos rfl]
    rfl
  · rw [if_neg h]
    have h0 : ResidueDegreeAbovePlace V Q = 0 := by
      unfold ResidueDegreeAbovePlace
      rw [dif_neg h]
    rw [h0]
    simp

end

end G
end PadicSections
