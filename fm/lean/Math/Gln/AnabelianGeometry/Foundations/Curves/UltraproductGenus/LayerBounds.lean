import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroup.FrobeniusConjugation
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.PrincipalDivisorDegree

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B

theorem ultrafilter_exists_eventually_eq_of_finite₂ {α : Type} [Finite α] (U : Ultrafilter ℕ) (f : ℕ → α) :
    ∃ a, ∀ᶠ i in (U : Filter ℕ), f i = a := by
  by_contra h
  push Not at h
  obtain ⟨i, hi⟩ := (Filter.eventually_all.2 h).exists
  exact hi (f i) rfl

theorem genus_nonneg₂ {K F : Type} [Field K] [Field F] [Algebra K F] (hF : IsFunField K F)
    {g : ℤ} (hg : IsGenus K F g) : 0 ≤ g := by
  obtain ⟨g', hg'⟩ := exists_nat_isGenus hF
  have := isGenus_unique₁₁ hg hg'
  omega

theorem ncard_range_union_range_le {α : Type} {n s : ℕ} (S : Fin n → α) (P : Fin s → α) :
    (Set.range S ∪ Set.range P).Finite ∧ (Set.range S ∪ Set.range P).ncard ≤ n + s := by
  refine ⟨(Set.finite_range S).union (Set.finite_range P), ?_⟩
  calc (Set.range S ∪ Set.range P).ncard ≤ (Set.range S).ncard + (Set.range P).ncard :=
        Set.ncard_union_le _ _
    _ ≤ n + s := by
        gcongr
        · rw [← Set.image_univ]; exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])
        · rw [← Set.image_univ]; exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])

end UltralimitFunctionField
end G
end PadicSections
