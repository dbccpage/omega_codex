import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open IntermediateField

theorem pow_mem_adjoin_pow_image {K M : Type} [Field K] [Field M] [Algebra K M] (p : ℕ) [ExpChar M p]
    (n : ℕ) (z : M) (hz : z ∈ IntermediateField.adjoin K ((· ^ p) '' Set.univ)) :
    z ^ (p ^ n) ∈ IntermediateField.adjoin K ((· ^ (p ^ (n + 1))) '' (Set.univ : Set M)) := by
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨w, -, rfl⟩ := hx
    apply IntermediateField.subset_adjoin
    refine ⟨w, trivial, ?_⟩
    simp only
    rw [← pow_mul, ← pow_succ']
  | algebraMap x =>
    rw [← map_pow]
    exact IntermediateField.algebraMap_mem _ _
  | add x y _ _ hx hy =>
    rw [add_pow_expChar_pow]
    exact add_mem hx hy
  | inv x _ hx =>
    rw [inv_pow]
    exact inv_mem hx
  | mul x y _ _ hx hy =>
    rw [mul_pow]
    exact mul_mem hx hy

theorem isSeparable_of_adjoin_pow_image_eq_top {K M : Type} [Field K] [Field M] [Algebra K M] (p : ℕ) [ExpChar K p]
    [FiniteDimensional K M]
    (h : IntermediateField.adjoin K ((· ^ p) '' (Set.univ : Set M)) = ⊤) :
    Algebra.IsSeparable K M := by
  have : ExpChar M p := expChar_of_injective_algebraMap (algebraMap K M).injective p
  set S := separableClosure K M
  have key : ∀ n, IntermediateField.adjoin K ((S : Set M) ∪ (· ^ (p ^ n)) '' Set.univ) = ⊤ := by
    intro n
    induction n with
    | zero =>
      rw [eq_top_iff]
      intro x _
      apply IntermediateField.subset_adjoin
      right
      exact ⟨x, trivial, by simp⟩
    | succ n ih =>
      rw [eq_top_iff, ← ih, IntermediateField.adjoin_le_iff]
      rintro x (hx | ⟨w, -, rfl⟩)
      · exact IntermediateField.subset_adjoin _ _ (Or.inl hx)
      · have hw : w ∈ IntermediateField.adjoin K ((· ^ p) '' (Set.univ : Set M)) := by
          rw [h]; trivial
        have := pow_mem_adjoin_pow_image (K := K) p n w hw
        refine (IntermediateField.adjoin.mono K _ _ ?_) this
        exact Set.subset_union_right
  have : FiniteDimensional S M := Module.Finite.of_restrictScalars_finite K S M
  have : ExpChar S p := expChar_of_injective_algebraMap (algebraMap K S).injective p
  set e := IsPurelyInseparable.exponent S M
  rw [← separableClosure.eq_top_iff, eq_top_iff, ← key e, IntermediateField.adjoin_le_iff]
  rintro x (hx | ⟨w, -, rfl⟩)
  · exact hx
  · obtain ⟨y, hy⟩ := IsPurelyInseparable.exponent_def' (K := S) (L := M) p w
    show w ^ p ^ IsPurelyInseparable.exponent (↥S) M ∈ S
    rw [← hy]
    exact y.2

end KummerReductionSourceData
end G
end PadicSections
