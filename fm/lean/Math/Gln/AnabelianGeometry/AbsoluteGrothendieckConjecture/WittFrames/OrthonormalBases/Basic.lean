import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.IntermediateStatements

namespace AbsoluteGrothendieck.WittFrames.UltrametricOrthonormalBases
noncomputable section

variable {K : Type} [NormedField K] {h : ℕ}

theorem normOn_zero {N : (Fin h → K) → ℝ} (hN : NormOn N) : N 0 = 0 := by
  have h1 := hN.smul 0 0
  simpa using h1

theorem normOn_neg {N : (Fin h → K) → ℝ} (hN : NormOn N) (x : Fin h → K) : N (-x) = N x := by
  have h1 := hN.smul (-1) x
  simpa using h1

theorem normOn_nonneg {N : (Fin h → K) → ℝ} (hN : NormOn N) (x : Fin h → K) : 0 ≤ N x := by
  have h1 := hN.add_le x (-x)
  rw [add_neg_cancel, normOn_zero hN, normOn_neg hN, max_self] at h1
  exact h1

theorem normOn_sub_le {N : (Fin h → K) → ℝ} (hN : NormOn N) (x y : Fin h → K) :
    N (x - y) ≤ max (N x) (N y) := by
  have h1 := hN.add_le x (-y)
  rwa [← sub_eq_add_neg, normOn_neg hN] at h1

theorem normOn_pos {N : (Fin h → K) → ℝ} (hN : NormOn N) {x : Fin h → K} (hx : x ≠ 0) :
    0 < N x :=
  lt_of_le_of_ne (normOn_nonneg hN x) (fun h0 => hx (hN.eq_zero x h0.symm))

theorem sum_sub_sum {l : ℕ} (e : Fin l → Fin h → K) (y y' : Fin l → K) :
    ∑ a, y a • e a - ∑ a, y' a • e a = ∑ a, (y - y') a • e a := by
  rw [← Finset.sum_sub_distrib]
  simp [sub_smul]

theorem res_le {N : (Fin h → K) → ℝ} {l : ℕ} {e : Fin l → Fin h → K} (hN : NormOn N) (he : IsOrthonormalFamilyFor N e)
    (w : Fin h → K) (y y' : Fin l → K) :
    N (w - ∑ a, y' a • e a) ≤ max (N (w - ∑ a, y a • e a)) ‖y - y'‖ := by
  have h1 : w - ∑ a, y' a • e a = (w - ∑ a, y a • e a) + ∑ a, (y - y') a • e a := by
    rw [← sum_sub_sum]; abel
  rw [h1, ← he (y - y')]
  exact hN.add_le _ _

theorem dist_le {N : (Fin h → K) → ℝ} {l : ℕ} {e : Fin l → Fin h → K} (hN : NormOn N) (he : IsOrthonormalFamilyFor N e)
    (w : Fin h → K) (y y' : Fin l → K) :
    ‖y - y'‖ ≤ max (N (w - ∑ a, y a • e a)) (N (w - ∑ a, y' a • e a)) := by
  have h1 : ∑ a, (y - y') a • e a = (w - ∑ a, y' a • e a) - (w - ∑ a, y a • e a) := by
    rw [← sum_sub_sum]; abel
  rw [← he (y - y'), h1, max_comm]
  exact normOn_sub_le hN _ _

end
end AbsoluteGrothendieck.WittFrames.UltrametricOrthonormalBases
