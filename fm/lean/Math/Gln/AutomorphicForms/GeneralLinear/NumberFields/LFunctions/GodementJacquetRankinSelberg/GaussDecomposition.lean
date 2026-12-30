import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetRankinSelberg.FirstColumnMatrices

open Matrix MeasureTheory Filter
open scoped Classical Topology

noncomputable section
namespace WeightedShifting.HoweGaussDecomposition
variable {F : Type} [NormedField F] {n : ℕ} {δ e : Fˣ}

theorem mul_sub_one (x y : Mx n F) : mul x y - one = mul (x - one) (y - one) + ((x - one) + (y - one)) := by
  rw [WeightedShifting.mul_sub, WeightedShifting.sub_mul, WeightedShifting.sub_mul]; simp only [WeightedShifting.mul_one, WeightedShifting.one_mul]; abel
theorem unipotent_iff {u : Mx n F} : Unipotent u ↔ ∀ i k, k ≤ i → (u - one : Mx n F) i k = 0 := by
  simp [Unipotent, WeightedShifting.one_apply, sub_eq_zero]
theorem unipotent_mul {u v : Mx n F} (hu : Unipotent u) (hv : Unipotent v) : Unipotent (mul u v) := by
  rw [unipotent_iff] at *
  intro i k h
  rw [mul_sub_one, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, hu i k h, hv i k h, mul_apply, Finset.sum_eq_zero, add_zero, add_zero]
  intro l _
  rcases le_total l i with h' | h'
  · rw [hu i l h', zero_mul]
  · rw [hv l k (h.trans h'), mul_zero]

variable [IsUltrametricDist F]
theorem howe_mul (he : ‖e.val‖ < 1) {x y : Mx n F} (hx : Howe δ e x) (hy : Howe δ e y) : Howe δ e (mul x y) := fun i k => by
  rw [mul_sub_one]
  exact add_le ((sum_mul_le (hx i) fun l => hy l k).trans (mul_le_of_le_one_left (radius_pos _).le he.le)) (add_le (hx i k) (hy i k))

theorem clear (he : ‖e.val‖ < 1) {h : Mx n F} (hh : Howe δ e h) (m : ℕ) : ∃ u v b, Unipotent u ∧ Howe δ e u ∧ Howe δ e v ∧ mul u v = one ∧ Howe δ e b ∧
    (∀ i k, i < k → n ≤ k.val + m → b i k = 0) ∧ h = mul u b := by
  have h1 : Howe δ e (one : Mx n F) := fun i k => by simpa using (radius_pos _).le
  induction m with
  | zero => exact ⟨one, one, h, fun i k _ => WeightedShifting.one_apply i k, h1, h1, by simp, hh, fun i k _ hk => absurd k.2 (by omega), by simp⟩
  | succ m ih =>
    obtain ⟨u, v, b, hu, hu', hv, huv, hb, hb', e1⟩ := ih
    by_cases hm : n ≤ m
    · exact ⟨u, v, b, hu, hu', hv, huv, hb, fun i k hk _ => hb' i k hk (by omega), e1⟩
    let p : Fin n := ⟨n - 1 - m, by omega⟩
    have hp : ‖b p p‖ = 1 := by
      have h2 : ‖b p p - 1‖ < ‖(1 : F)‖ := by simpa [WeightedShifting.one_apply, radius_zero] using (hb p p).trans_lt (by simpa [radius_zero] using he)
      have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h2.ne
      rw [max_eq_right h2.le] at this
      simpa using this
    have hp0 : b p p ≠ 0 := by intro h0; simp [h0] at hp
    let N : Mx n F := fun i l => if l = p then (if i < p then b i p / b p p else 0) else 0
    have hN (x : Mx n F) (i k) : mul N x i k = if i < p then b i p / b p p * x p k else 0 := by simp [mul_apply, N]
    have hs (i k : Fin n) : ‖N i k‖ ≤ radius δ e (k.val - i.val) := by
      simp only [N]
      split_ifs with h3 h4
      · simpa [h3, hp, WeightedShifting.one_apply, h4.ne] using hb i p
      all_goals simpa using (radius_pos _).le
    have hNN : mul N N = 0 := by funext i k; rw [hN]; simp [N]
    have hpm : mul (one + N) (one - N) = one := by
      rw [WeightedShifting.add_mul, WeightedShifting.mul_sub N, hNN]; simp
    have ha : Howe δ e (one + N) := fun i k => by simpa using hs i k
    have hc : Howe δ e (one - N) := fun i k => by simpa using hs i k
    refine ⟨mul u (one + N), mul (one - N) v, mul (one - N) b, unipotent_mul hu (unipotent_iff.2 fun i k hk => ?_), howe_mul he hu' ha, howe_mul he hc hv, ?_,
      howe_mul he hc hb, fun i k hk hk' => ?_, ?_⟩
    · simp only [add_sub_cancel_left, N]
      split_ifs with h3 h4
      · exact absurd h4 (by rw [← h3]; exact hk.not_gt)
      all_goals rfl
    · rw [WeightedShifting.mul_assoc, ← WeightedShifting.mul_assoc _ _ v, hpm, WeightedShifting.one_mul, huv]
    · rw [WeightedShifting.sub_mul, WeightedShifting.one_mul, Pi.sub_apply, Pi.sub_apply, hN]
      by_cases hkp : k = p
      · subst hkp; simp [hk, hp0]
      · have h5 : k.val ≠ n - 1 - m := fun h => hkp (Fin.ext h)
        rw [hb' i k hk (by omega), hb' p k (by simp only [Fin.lt_def, p]; omega) (by omega)]; simp
    · rw [WeightedShifting.mul_assoc, ← WeightedShifting.mul_assoc _ _ b, hpm, WeightedShifting.one_mul, e1]

end HoweGaussDecomposition
open HoweGaussDecomposition in
theorem s_gauss : St_gauss := by
  intro F _ _ _ _ _ μ ψ δ n H _ e h he hh
  obtain ⟨u, v, b, hu, hu', hv, huv, hb, hb', e1⟩ := clear he hh n
  have hl (i k) (hk : i < k) : b i k = 0 := hb' i k hk (by omega)
  refine ⟨u, b, hu, hu', ?_, hb, hl, e1, H.congr ?_⟩
  · rw [Matrix.inv_eq_right_inv (B := of v) (congrArg of huv)]; exact hv
  · have e2 : h - u = mul (u - one) (b - one) + (b - one) := by
      rw [e1, WeightedShifting.mul_sub, WeightedShifting.sub_mul, WeightedShifting.sub_mul]; simp only [WeightedShifting.mul_one, WeightedShifting.one_mul]; abel
    simp only [above, ← Finset.sum_sub_distrib]
    refine sum_le (norm_nonneg _) fun i => sum_le (norm_nonneg _) fun k => ?_
    split_ifs with h1
    · have hik : i < k := by rw [Fin.lt_def]; omega
      have h2 := sum_mul_le (hu' i) fun l => hb l k
      rw [show (k.val : ℤ) - i.val = 1 by omega, radius_one] at h2
      have h3 := congrFun (congrFun e2 i) k
      simp only [Pi.sub_apply, Pi.add_apply, hl i k hik, WeightedShifting.one_apply, hik.ne, if_false, sub_zero, add_zero] at h3
      rw [h3]; exact h2
    · simp

end WeightedShifting
