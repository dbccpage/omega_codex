import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.ProductInHeart

namespace FormsAsCovers.Summit.Far.Subquotient₃
open RamanujanBound Finset

theorem exists_weights (r n : ℕ) : ∃ w : ℕ → ℝ, ∀ {G : Type} [AddCommGroup G] {f : G → ℝ} {h}, (fwdDiff h)^[r + 1] f = 0 → ∀ g,
    f g = ∑ j ∈ range (r + 1), w j * f (g + (n + j) • h) := by
  induction n with
  | zero => exact ⟨Pi.single 0 1, fun _ g => by simp [Pi.single_apply]⟩
  | succ n ih =>
  obtain ⟨w, ih⟩ := ih
  refine ⟨fun j => (if j < r then w (j + 1) else 0) + w 0 * (-1) ^ r * ((-1) ^ (r - j) * (r + 1).choose (j + 1)), fun {G _ f h} z g => ?_⟩
  have := (fwdDiff_iter_eq_sum_shift h f (r + 1) (g + n • h)).symm.trans (congrFun z _)
  have deg (j) : n + 1 + j = n + (j + 1) := by omega
  rw [sum_range_succ', Pi.zero_apply, add_eq_zero_iff_eq_neg] at this
  simp only [add_assoc g, ← add_smul, zsmul_eq_mul, Nat.add_sub_add_right] at this
  push_cast at this
  simp only [add_mul, sum_add_distrib, mul_assoc (w 0 * _), ← mul_sum, deg, this]
  rw [ih z, sum_range_succ', sum_range_succ, ite_eq_right (lt_irrefl r), zero_mul, add_zero (∑ _ ∈ _, _)]
  congr 1
  · exact sum_congr rfl fun j m => by rw [ite_eq_left (mem_range.1 m)]
  obtain e | e := neg_one_pow_eq_or ℝ r <;> simp [pow_succ, e]

end FormsAsCovers.Summit.Far.Subquotient₃
