import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace AdjoinLeSpan

open IntermediateField

variable {L1 L A E1 : Type} [Field L1] [Field L] [Field A] [Field E1]
  [Algebra L1 L] [Algebra L A] [Algebra L1 E1] [FiniteDimensional L1 E1]

theorem img_mem (j : E1 →+* A)
    (hj : ∀ x : L1, j (algebraMap L1 E1 x) = algebraMap L A (algebraMap L1 L x)) (y : E1) :
    j y ∈ Submodule.span L (Set.range (j ∘ Module.finBasis L1 E1)) := by
  set b := Module.finBasis L1 E1
  rw [← b.sum_repr y, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul, hj, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem span_mul (j : E1 →+* A)
    (hj : ∀ x : L1, j (algebraMap L1 E1 x) = algebraMap L A (algebraMap L1 L x)) (x y : A)
    (hx : x ∈ Submodule.span L (Set.range (j ∘ Module.finBasis L1 E1)))
    (hy : y ∈ Submodule.span L (Set.range (j ∘ Module.finBasis L1 E1))) :
    x * y ∈ Submodule.span L (Set.range (j ∘ Module.finBasis L1 E1)) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at h
  refine (Submodule.span_le.2 ?_) h
  rintro _ ⟨a, ⟨i, rfl⟩, c, ⟨r, rfl⟩, rfl⟩
  simp only [Function.comp_apply, ← map_mul]
  exact img_mem j hj _

theorem adj_le_span (j : E1 →+* A)
    (hj : ∀ x : L1, j (algebraMap L1 E1 x) = algebraMap L A (algebraMap L1 L x)) :
    ∀ x ∈ adjoin L (Set.range j), x ∈ Submodule.span L (Set.range (j ∘ Module.finBasis L1 E1)) := by
  set V := Submodule.span L (Set.range (j ∘ Module.finBasis L1 E1))
  let S : Subalgebra L A := V.toSubalgebra (by simpa using img_mem j hj 1) (span_mul j hj)
  have : FiniteDimensional L V := FiniteDimensional.span_of_finite L (Set.finite_range _)
  have : FiniteDimensional L S := this
  have hinv : ∀ x ∈ S, x⁻¹ ∈ S := by
    intro x hx
    have hi : IsIntegral L (⟨x, hx⟩ : S) := IsIntegral.of_finite L _
    exact S.inv_mem_of_algebraic (x := ⟨x, hx⟩) (hi.map S.val).isAlgebraic
  let F := S.toIntermediateField hinv
  have hle : adjoin L (Set.range j) ≤ F := by
    rw [adjoin_le_iff]
    rintro _ ⟨y, rfl⟩
    exact img_mem j hj y
  intro x hx
  exact hle hx

end AdjoinLeSpan
end G
end PadicSections
