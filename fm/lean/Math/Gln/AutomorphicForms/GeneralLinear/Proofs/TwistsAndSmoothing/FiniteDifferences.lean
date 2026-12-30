import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.InvariantSpace
import Gln.AutomorphicForms.GeneralLinear.TwistsAndSmoothing.ModerateGrowth

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionSmoothingProof

section diff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fd_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (h : E) (N : ℕ) : ∀ (f : E → F) (f' : E → E →L[ℝ] F),
    (∀ y, HasFDerivAt f (f' y) y) → ∀ y, HasFDerivAt ((fwdDiff h)^[N] f) ((fwdDiff h)^[N] f' y) y := by
  induction N with
  | zero => intro f f' hf y; simpa using hf y
  | succ N ih =>
    intro f f' hf y
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (fwdDiff h f) (fwdDiff h f') (fun z => ((hasFDerivAt_comp_add_right h).2 (hf (z + h))).sub (hf z)) y

theorem fd_bound (N : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (β : E → F), ContDiff ℝ ∞ β → HasCompactSupport β →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x h, ‖(fwdDiff h)^[N] β x‖ ≤ C * ‖h‖ ^ N := by
  induction N with
  | zero =>
    intro F _ _ β hβ hs
    obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hβ.continuous
    exact ⟨max C 0, le_max_right _ _, fun x h => by
      rw [pow_zero, mul_one]; exact (hC x).trans (le_max_left _ _)⟩
  | succ N ih =>
    intro F _ _ β hβ hs
    obtain ⟨C, C0, hC⟩ := ih (fderiv ℝ β) (hβ.fderiv_right (m := ∞) (by simp)) (hs.fderiv ℝ)
    refine ⟨C, C0, fun x h => ?_⟩
    rw [Function.iterate_succ_apply']
    have hd := fd_deriv h N β (fderiv ℝ β) fun y => (hβ.differentiable (by simp) y).hasFDerivAt
    have := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (s := Set.univ) (x := x) (y := x + h)
      (fun y _ => (hd y).hasFDerivWithinAt) (fun y _ => hC y h) convex_univ trivial trivial
    rw [add_sub_cancel_left] at this
    rw [pow_succ, ← mul_assoc]
    exact this

theorem fd_sum (β : E → ℂ) (hβ : ContDiff ℝ ∞ β) (hs : HasCompactSupport β) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x h, ‖∑ j ∈ Finset.range (N + 1), (-1) ^ j * (N.choose j : ℂ) * β (x + j • h)‖ ≤ C * ‖h‖ ^ N := by
  obtain ⟨C, C0, hC⟩ := fd_bound N β hβ hs
  refine ⟨C, C0, fun x h => ?_⟩
  have : ∑ j ∈ Finset.range (N + 1), (-1) ^ j * (N.choose j : ℂ) * β (x + j • h) = (-1) ^ N * (fwdDiff h)^[N] β x := by
    rw [fwdDiff_iter_eq_sum_shift, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    rw [zsmul_eq_mul, Nat.add_sub_cancel_left]
    push_cast
    have e : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
    rw [pow_add]
    linear_combination (-(-1 : ℂ) ^ j * ((j + m).choose j : ℂ) * β (x + j • h)) * e
  rw [this, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact hC x h
end diff

end GeneralLinearForms.Proofs₂.ConvolutionSmoothingProof
