import Gln.GaussianModel.FiniteCovers.InfinitePlace.Defs
import Gln.GaussianModel.QuaternionForms.Disc.Group.Haar

namespace FiniteCoverTheory.Infinity
open QuaternionForms MeasureTheory Set Metric Quaternion
open scoped ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [Scaled G] (w : G ≃ₜ* WeilReal)

theorem val_toWeil (u : ℂˣ) : (toWeil u).1.1 = (u.1 : ℍ) := rfl

theorem norm_part_le (q : ℍ) : ‖(⟨q.re, q.imI⟩ : ℂ)‖ ≤ ‖q‖ := by
  rw [← mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _) |>.symm, ← normSq_eq_norm_mul_self, Complex.norm_mul_self_eq_normSq, normSq_def',
    Complex.normSq_mk]
  nlinarith [sq_nonneg q.imJ, sq_nonneg q.imK]

theorem norm_coeComplex (z : ℂ) : ‖(z : ℍ)‖ = ‖z‖ := by
  rw [← mul_self_inj (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_mul_self, Complex.norm_mul_self_eq_normSq, normSq_def', Complex.normSq_apply]
  simp [sq]

theorem exists_toWeil {x : WeilReal} (h : ‖x.1.1 - 1‖ < 1) : ∃ u, toWeil u = x ∧ ‖u.1 - 1‖ ≤ ‖x.1.1 - 1‖ := by
  have l : ‖(⟨x.1.1.re, x.1.1.imI⟩ - 1 : ℂ)‖ ≤ ‖x.1.1 - 1‖ := norm_part_le (x.1.1 - 1)
  have n : (⟨x.1.1.re, x.1.1.imI⟩ : ℂ) ≠ 0 := fun e => by simp [e] at l; linarith
  obtain ⟨a, b⟩ := x.2.resolve_right fun e => n (Complex.ext e.1 e.2)
  exact ⟨.mk0 _ n, Subtype.ext (Units.ext (by ext <;> simp [val_toWeil, a, b])), l⟩

variable (n : ∀ σ, ‖(w σ).1.1‖ = Real.exp (pos σ / 2))
include n

theorem haar_ball_le : ∃ C ≠ ∞, ∀ r ∈ Icc (0 : ℝ) 8⁻¹, haar G {σ | ‖(w σ).1.1 - 1‖ ≤ r} ≤ C * .ofReal (r ^ 2) := by
  let A := closedBall (1 : ℂ) 2⁻¹
  let K : Set G := pos ⁻¹' Icc (2 * Real.log 4⁻¹) (2 * Real.log 2)
  have k : IsCompact K := Scaled.isCompact_pos ..
  have a : volume A ≠ 0 := (measure_closedBall_pos _ _ (by simp)).ne'
  refine ⟨.ofReal 4 * NNReal.pi * haar G K / volume A, ENNReal.div_ne_top (ENNReal.mul_ne_top (by finiteness) k.measure_lt_top.ne) a, fun r ⟨z, l⟩ => ?_⟩
  have norm {x} (m : x ∈ A) : |‖x‖ - 1| ≤ 2⁻¹ := by simpa using (abs_norm_sub_norm_le x 1).trans (mem_closedBall_iff_norm.1 m)
  let S : Set (ℂ × G) := {p | p.1 ∈ A ∧ ‖(w p.2).1.1 - (p.1 : ℍ)‖ ≤ 2 * r}
  have s : MeasurableSet S := (measurableSet_closedBall.preimage measurable_fst).inter (isClosed_le
    (((Units.continuous_val.comp (continuous_subtype_val.comp w.continuous)).snd'.sub
      ofComplex.toLinearMap.continuous_of_finiteDimensional.fst').norm) continuous_const).measurableSet
  rw [← ENNReal.mul_div_right_comm, ENNReal.le_div_iff_mul_le (.inl a) (.inl measure_closedBall_lt_top.ne)]
  calc _ ≤ volume.prod (haar G) S := ?_
    _ ≤ .ofReal (2 * r) ^ 2 * NNReal.pi * haar G K := ?_
    _ = _ := by rw [← ENNReal.ofReal_pow (by positivity), show (2 * r) ^ 2 = 4 * r ^ 2 by ring, ENNReal.ofReal_mul (by simp)]; ring
  · rw [Measure.prod_apply s, ← lintegral_indicator_const measurableSet_closedBall]
    refine lintegral_mono (indicator_le fun x m => ?_)
    have b := abs_le.1 (norm m)
    rw [← measure_preimage_mul (haar G) (w.symm (toWeil (.mk0 x (norm_pos_iff.1 (by linarith))))) (_ ⁻¹' S)]
    refine measure_mono fun σ (h : _ ≤ r) => ⟨m, ?_⟩
    simp only [map_mul, w.apply_symm_apply, Subgroup.coe_mul, Units.val_mul, val_toWeil, Units.val_mk0]
    rw [← mul_sub_one, norm_mul, norm_coeComplex]; gcongr; linarith
  rw [Measure.prod_apply_symm s, ← lintegral_indicator_const k.measurableSet]
  refine lintegral_mono (le_indicator (fun σ _ => ?_) fun σ m => (measure_mono_null (fun x h => m ?_) measure_empty).le)
  · rw [← Complex.volume_closedBall ⟨(w σ).1.1.re, (w σ).1.1.imI⟩]
    exact measure_mono fun x h => mem_closedBall_iff_norm'.2 ((norm_part_le _).trans h.2)
  have b := abs_le.1 (norm h.1)
  have c := abs_le.1 ((abs_norm_sub_norm_le ..).trans h.2)
  simp only [n, norm_coeComplex] at b c
  have := (Real.log_le_iff_le_exp (x := 4⁻¹) (y := pos σ / 2) (by simp)).2 (by linarith)
  have := (Real.le_log_iff_exp_le (y := 2) (x := pos σ / 2) (by simp)).2 (by linarith)
  constructor <;> linarith

theorem lintegral_weil_le (b : ℝ) : ∃ C ≠ ∞, ∀ (F : G → ℝ≥0∞) (M) (m : ℕ → ℝ≥0∞), F 1 = 0 → F ≤ (pos ⁻¹' Icc (-b) b).indicator (fun _ => M) →
    (∀ k u, ‖u.1 - 1‖ ≤ 2⁻¹ ^ k → F (w.symm (toWeil u)) ≤ m k) → ∫⁻ σ, (‖1 - (w σ).1.1⁻¹‖ₑ ^ 2)⁻¹ * F σ ∂haar G ≤ C * (M + ∑' k, m k) := by
  obtain ⟨C, c, h⟩ := haar_ball_le w n
  set K : Set G := pos ⁻¹' Icc (-b) b
  have k : IsCompact K := Scaled.isCompact_pos ..
  have := (k.measure_lt_top (μ := haar G)).ne
  refine ⟨max (.ofReal ((2 / 8⁻¹) ^ 2) * haar G K) (C * .ofReal 16), by finiteness, fun F M m one le near => ?_⟩
  let B (k : ℕ) := {σ | ‖(w σ).1.1 - 1‖ ≤ 2⁻¹ ^ (k + 3)}
  have mB k : MeasurableSet (B k) :=
    (isClosed_le ((Units.continuous_val.comp (continuous_subtype_val.comp w.continuous)).sub continuous_const).norm continuous_const).measurableSet
  have dens {q : ℍˣ} {r : ℝ} (p : 0 < r) (o : r ≤ 1) (l : r ≤ ‖q.1 - 1‖) : (‖1 - q.1⁻¹‖ₑ ^ 2)⁻¹ ≤ .ofReal ((2 / r) ^ 2) := by
    have e : ‖q.1‖ * ‖1 - q.1⁻¹‖ = ‖q.1 - 1‖ := by rw [← norm_mul, mul_sub, mul_inv_cancel₀ q.ne_zero, mul_one]
    have t : ‖q.1‖ - 1 ≤ ‖q.1 - 1‖ := by simpa using norm_sub_norm_le q.1 1
    rw [← inv_div, inv_pow, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity), ← ofReal_norm]
    gcongr
    exact le_of_mul_le_mul_left (by nlinarith) (norm_pos_iff.2 q.ne_zero)
  calc _ ≤ ∫⁻ σ, K.indicator (fun _ => .ofReal ((2 / 8⁻¹) ^ 2) * M) σ +
        ∑' k, (B k).indicator (fun _ => .ofReal ((2 / 2⁻¹ ^ (k + 4)) ^ 2) * m (k + 3)) σ ∂haar G := lintegral_mono fun σ => ?_
    _ ≤ _ := ?_
  · obtain rfl | ne := eq_or_ne σ 1
    · simp [one]
    obtain l | l := le_total 8⁻¹ ‖(w σ).1.1 - 1‖
    · rw [indicator_const_mul]; exact le_add_right (mul_le_mul' (dens (by simp) (by norm_num) l) (le σ))
    have p : 0 < ‖(w σ).1.1 - 1‖ := by simpa [sub_eq_zero] using ne
    obtain ⟨k, lo, hi⟩ := exists_nat_pow_near_of_lt_one (x := 8 * ‖(w σ).1.1 - 1‖) (y := 2⁻¹) (by positivity) (by linarith) (by simp) (by norm_num)
    have mem : σ ∈ B k := show _ ≤ (_ : ℝ) by rw [pow_add]; linarith
    obtain ⟨u, e, d⟩ := exists_toWeil (x := w σ) (by linarith)
    refine le_add_left (le_trans ?_ (ENNReal.le_tsum k))
    rw [indicator_of_mem mem]
    exact mul_le_mul' (dens (by positivity) (pow_le_one₀ (by simp) (by norm_num)) (by rw [pow_add] at lo ⊢; linarith))
      (by simpa [e] using near _ u (d.trans mem))
  rw [lintegral_add_left (measurable_const.indicator k.measurableSet), lintegral_tsum fun k => (measurable_const.indicator (mB k)).aemeasurable, mul_add]
  simp only [lintegral_indicator_const, mB, k.measurableSet]
  refine add_le_add (by rw [mul_right_comm]; gcongr; exact le_max_left ..) ?_
  grw [← le_max_right, ← ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective 3) m, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  grw [show haar G (B k) ≤ _ from h _ ⟨by positivity, (pow_le_pow_of_le_one (by simp) (by norm_num) (Nat.le_add_left 3 k)).trans (by norm_num)⟩]
  rw [show (16 : ℝ) = (2 / 2⁻¹ ^ (k + 4)) ^ 2 * (2⁻¹ ^ (k + 3)) ^ 2 by rw [pow_succ _ (k + 3)]; field_simp; norm_num, ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (by ring)

end FiniteCoverTheory.Infinity
