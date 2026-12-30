import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.InnerProductSpace.Orthogonal
open scoped InnerProductSpace
noncomputable section
namespace TwistedTraceFormula.S.CasimirFiniteness
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem fin_of_compact {ι : Type} (T : E →L[ℂ] E) (hT : IsCompactOperator T) (S : Set ι) (y : ι → E)
    (n1 : ∀ i ∈ S, ‖y i‖ = 1) (orth : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ⟪y i, y j⟫_ℂ = 0)
    (near : ∀ i ∈ S, ‖T (y i) - y i‖ ≤ 1 / 4) : S.Finite := by
  obtain ⟨C, hC, hCs⟩ := hT.image_closedBall_subset_compact 1
  obtain ⟨t, ht, cov⟩ := Metric.totallyBounded_iff.1 hC.totallyBounded (1 / 8) (by norm_num)
  have mem : ∀ i ∈ S, ∃ c ∈ t, T (y i) ∈ Metric.ball c (1 / 8) := fun i hi => by
    have : T (y i) ∈ C := hCs ⟨y i, by simp [n1 i hi], rfl⟩
    simpa using cov this
  choose! f f1 f2 using mem
  refine Set.Finite.of_finite_image (f := f) (ht.subset ?_) fun i hi j hj e => ?_
  · rintro _ ⟨i, hi, rfl⟩; exact f1 i hi
  · by_contra ne
    have a := f2 i hi
    have b := f2 j hj
    rw [e] at a
    rw [Metric.mem_ball, dist_eq_norm] at a b
    have h1 : ‖T (y i) - T (y j)‖ ≤ 1 / 4 := by
      have := norm_sub_le (T (y i) - f j) (T (y j) - f j)
      rw [sub_sub_sub_cancel_right] at this
      linarith
    have h2 : ‖y i - y j‖ ≤ 3 / 4 := by
      have e1 : y i - y j = (T (y i) - T (y j)) - (T (y i) - y i) + (T (y j) - y j) := by abel
      rw [e1]
      have := norm_add_le ((T (y i) - T (y j)) - (T (y i) - y i)) (T (y j) - y j)
      have := norm_sub_le (T (y i) - T (y j)) (T (y i) - y i)
      have := near i hi
      have := near j hj
      linarith
    have h3 : ‖y i - y j‖ ^ 2 = 2 := by
      have := norm_sub_sq (𝕜 := ℂ) (y i) (y j)
      rw [this, orth i hi j hj ne, n1 i hi, n1 j hj]; norm_num
    nlinarith [norm_nonneg (y i - y j)]
theorem sum_norm_sq_add_eq_sum_norm_sub_sq_add {J : Type} [Fintype J] (p q : J → E) :
    ∑ j, (‖p j‖ ^ 2 + ‖q j‖ ^ 2) = ∑ j, ‖p j - q j‖ ^ 2 + 2 * ∑ j, RCLike.re ⟪q j, p j⟫_ℂ := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_sub_sq (𝕜 := ℂ), inner_re_symm (𝕜 := ℂ) (p j) (q j)]
  ring
end TwistedTraceFormula.S.CasimirFiniteness
