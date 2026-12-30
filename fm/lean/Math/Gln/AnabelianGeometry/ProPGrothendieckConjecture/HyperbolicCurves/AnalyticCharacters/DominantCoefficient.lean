import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Characters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.CharacterInversion

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open PowerSeries Filter ProPGrothendieck.SeriesGrowthTranscendence
variable {C : Type} [NormedField C] [IsUltrametricDist C]
def isDominantIndex (r : ℝ) (f : C⟦X⟧) (j : ℕ) (x : ℝ) : Prop :=
  Bd r x f ∧ x ≤ ‖coeff j f‖ * r ^ j ∧ ∀ k < j, ‖coeff k f‖ * r ^ k < x
theorem isDominantIndex_mul {r x y : ℝ} {f g : C⟦X⟧} {i j : ℕ} (hr : 0 ≤ r) (hx : 0 < x) (hy : 0 < y)
    (hf : isDominantIndex r f i x) (hg : isDominantIndex r g j y) : isDominantIndex r (f * g) (i + j) (x * y) := by
  classical
  have key : ∀ k, ∀ z ∈ Finset.HasAntidiagonal.antidiagonal k, z.1 < i ∨ z.2 < j →
      ‖coeff z.1 f * coeff z.2 g‖ * r ^ k < x * y := by
    intro k z hz hlt
    rw [norm_coeff_mul_coeff_mul_pow r f g hz]
    rcases hlt with h1 | h1
    · exact (mul_le_mul_of_nonneg_left (hg.1 _) (by positivity)).trans_lt (mul_lt_mul_of_pos_right (hf.2.2 _ h1) hy)
    · exact (mul_le_mul_of_nonneg_right (hf.1 _) (by positivity)).trans_lt (mul_lt_mul_of_pos_left (hg.2.2 _ h1) hx)
  refine ⟨series_bounded_mul hr hf.1 hg.1, ?_, fun k hk => ?_⟩
  · have hm : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal (i + j) := Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
    rw [coeff_mul, ← Finset.add_sum_erase _ _ hm]
    set S := ∑ z ∈ (Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j), coeff z.1 f * coeff z.2 g with hS
    have h1 : ‖-S‖ * r ^ (i + j) < x * y := by
      rw [norm_neg]
      refine norm_sum_mul_lt_ultrametric _ _ (pow_nonneg hr _) (mul_pos hx hy) fun z hz => ?_
      obtain ⟨hz1, hz2⟩ := Finset.mem_erase.1 hz
      refine key _ z hz2 ?_
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hz2
      by_contra hc
      exact hz1 (Prod.ext (by simp only; omega) (by simp only; omega))
    by_contra hc
    have h2 := norm_add_mul_lt_ultrametric (pow_nonneg hr _) (not_le.1 hc) h1
    rw [add_neg_cancel_right, norm_coeff_mul_coeff_mul_pow r f g hm] at h2
    exact absurd (mul_le_mul hf.2.1 hg.2.1 hy.le (by positivity)) (not_le.2 h2)
  · rw [coeff_mul]
    refine norm_sum_mul_lt_ultrametric _ _ (pow_nonneg hr _) (mul_pos hx hy) fun z hz => key _ z hz ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hz
    omega
omit [IsUltrametricDist C] in
theorem exists_isDominantIndex_of_coeff_pos {r R B : ℝ} {f : C⟦X⟧} (hr : 0 < r) (hR : r < R) (hf : Bd R B f) (j : ℕ)
    (hj : 0 < ‖coeff j f‖ * r ^ j) : ∃ i x, isDominantIndex r f i x := by
  classical
  have hR0 : 0 < R := hr.trans hR
  have ht : Tendsto (fun k => ‖coeff k f‖ * r ^ k) atTop (nhds 0) := by
    have h1 : Tendsto (fun k : ℕ => B * (r / R) ^ k) atTop (nhds (B * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hR0).2 hR)).const_mul B
    rw [mul_zero] at h1
    refine squeeze_zero (fun k => by positivity) (fun k => ?_) h1
    calc ‖coeff k f‖ * r ^ k = (‖coeff k f‖ * R ^ k) * (r / R) ^ k := by rw [div_pow]; field_simp
      _ ≤ B * (r / R) ^ k := mul_le_mul_of_nonneg_right (hf k) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hj))
  have hjN : j ∈ Finset.range N := Finset.mem_range.2 (not_le.1 fun h => lt_irrefl _ (hN j h))
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image (Finset.range N) (fun k => ‖coeff k f‖ * r ^ k) ⟨j, hjN⟩
  have hex : ∃ k, ‖coeff i f‖ * r ^ i ≤ ‖coeff k f‖ * r ^ k := ⟨i, le_rfl⟩
  refine ⟨Nat.find hex, ‖coeff i f‖ * r ^ i, fun k => ?_, Nat.find_spec hex, fun k hk => not_le.1 (Nat.find_min hex hk)⟩
  by_cases hk : k < N
  · exact hi k (Finset.mem_range.2 hk)
  · exact (hN k (not_lt.1 hk)).le.trans (hi j hjN)
theorem coeff_bound_derivative {r M : ℝ} {f : C⟦X⟧} (hr : 0 < r) (h : Bd r M f) : Bd r (M / r) (PowerSeries.derivative (R := C) f) := fun k => by
  rw [coeff_derivative, le_div_iff₀ hr, mul_assoc, ← pow_succ, norm_mul, ← Nat.cast_succ]
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one C _)) (by positivity)).trans (h _)
omit [IsUltrametricDist C] in
theorem exists_pos_isDominantIndex_of_ne_zero {r R B : ℝ} {f : C⟦X⟧} (hr : 0 < r) (hR : r < R) (hf : Bd R B f) (o : f ≠ 0) : ∃ i x, 0 < x ∧ isDominantIndex r f i x := by
  obtain ⟨j, hj⟩ := not_forall.1 (mt PowerSeries.ext o)
  have : 0 < ‖coeff j f‖ * r ^ j := mul_pos (norm_pos_iff.2 hj) (pow_pos hr j)
  obtain ⟨i, x, h⟩ := exists_isDominantIndex_of_coeff_pos hr hR hf j this
  exact ⟨i, x, this.trans_le (h.1 j), h⟩
theorem dominantCoeff_key {r R M N : ℝ} {f g : C⟦X⟧} {c : C} (hr : 0 < r) (hR : r < R) (hf : Bd R M f) (hg : Bd R N g) (f0 : f ≠ 0) (g0 : g ≠ 0)
    (e : c • (f * g) = PowerSeries.derivative (R := C) f * g - f * PowerSeries.derivative (R := C) g) : ‖c‖ * r ≤ 1 := by
  obtain ⟨i, x, hx, a⟩ := exists_pos_isDominantIndex_of_ne_zero hr hR hf f0
  obtain ⟨j, y, hy, b⟩ := exists_pos_isDominantIndex_of_ne_zero hr hR hg g0
  have k := series_bounded_sub hr.le (series_bounded_mul hr.le (coeff_bound_derivative hr a.1) b.1) (by simpa only [div_mul_eq_mul_div, mul_div_assoc] using series_bounded_mul hr.le a.1 (coeff_bound_derivative hr b.1)) (i + j)
  rw [← e, coeff_smul, smul_eq_mul, norm_mul, mul_assoc] at k
  have := (mul_le_mul_of_nonneg_left (isDominantIndex_mul hr.le hx hy a b).2.1 (norm_nonneg c)).trans k
  rw [div_mul_eq_mul_div, le_div_iff₀ hr, mul_right_comm] at this
  exact (mul_le_iff_le_one_left (mul_pos hx hy)).1 this
variable [CharZero C]
omit [IsUltrametricDist C] in
theorem derivative_exponential_series (a : C) : PowerSeries.derivative (R := C) (ex a) = PowerSeries.C a * ex a := PowerSeries.ext fun k => by
  have := congrArg (coeff k) (derivative_exp C)
  rw [coeff_derivative] at this
  rw [coeff_derivative, coeff_C_mul, ex, coeff_rescale, coeff_rescale, ← this]
  ring
theorem sum_filter_exp_mul_eq_zero_of_sum_eq_zero {I : Type} [DecidableEq I] (a : I → C) (P : I → Prop) [DecidablePred P] {r R : ℝ} (hr : 0 < r) (hR : r < R) (hP : ∀ i j, P i → ‖a i - a j‖ * r ≤ 1 → P j) (S : Finset I) :
    ∀ f : I → C⟦X⟧, (∀ k, ∃ M, Bd R M (f k)) → ∑ k ∈ S, ex (a k) * f k = 0 → ∑ k ∈ S with P k, ex (a k) * f k = 0 := by
  induction S using Finset.strongInduction with | H S ih => ?_
  intro f hf h
  have R0 := hr.trans hR
  have L : ∀ j ∈ S, f j * PowerSeries.derivative (R := C) (∑ k ∈ S with P k, ex (a k) * f k) = (PowerSeries.C (a j) * f j + PowerSeries.derivative (R := C) (f j)) * ∑ k ∈ S with P k, ex (a k) * f k := fun j m => by
    let F : I → C⟦X⟧ := fun k => (a k - a j) • (f j * f k) - (PowerSeries.derivative (R := C) (f j) * f k - f j * PowerSeries.derivative (R := C) (f k))
    have e : ∀ T : Finset I, ∑ k ∈ T.erase j, ex (a k) * F k = f j * PowerSeries.derivative (R := C) (∑ k ∈ T, ex (a k) * f k) - (PowerSeries.C (a j) * f j + PowerSeries.derivative (R := C) (f j)) * ∑ k ∈ T, ex (a k) * f k := fun T => by
      rw [Finset.sum_erase _ (by simp [F, mul_comm]), map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [F, Derivation.leibniz, derivative_exponential_series, smul_eq_mul, smul_eq_C_mul, map_sub]
      ring
    rw [← sub_eq_zero, ← e, ← Finset.filter_erase]
    refine ih _ (Finset.erase_ssubset m) F (fun k => ?_) (by rw [e, h]; simp)
    obtain ⟨M, x⟩ := hf j
    obtain ⟨N, y⟩ := hf k
    exact ⟨_, series_bounded_sub R0.le (series_bounded_mono (series_bounded_smul _ (series_bounded_mul R0.le x y)) R0.le le_rfl (le_max_left _ _)) (series_bounded_mono (series_bounded_sub R0.le (series_bounded_mul R0.le (coeff_bound_derivative R0 x) y)
      (by simpa only [div_mul_eq_mul_div, mul_div_assoc] using series_bounded_mul R0.le x (coeff_bound_derivative R0 y))) R0.le le_rfl (le_max_right _ _))⟩
  by_contra g0
  obtain ⟨j, m, j0⟩ := Finset.exists_ne_zero_of_sum_ne_zero g0
  rw [← Finset.sum_filter_add_sum_filter_not S P] at h
  obtain ⟨i, n, i0⟩ := Finset.exists_ne_zero_of_sum_ne_zero fun o : ∑ k ∈ S with ¬ P k, ex (a k) * f k = 0 => g0 (by rwa [o, add_zero] at h)
  rw [Finset.mem_filter] at m n
  refine n.2 (hP j i m.2 (dominantCoeff_key hr hR (hf i).choose_spec (hf j).choose_spec (right_ne_zero_of_mul i0) (right_ne_zero_of_mul j0) (mul_right_cancel₀ g0 ?_)))
  rw [smul_eq_C_mul, map_sub]
  linear_combination f j * L i n.1 - f i * L j m.1
theorem exponentialRelationSplits_holds : ExponentialRelationSplits := by
  classical
  intro p _ s n a f R M hR hf h b
  have hr : (0 : ℝ) < p ^ n := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n
  refine sum_filter_exp_mul_eq_zero_of_sum_eq_zero a _ hr hR (fun i j x y => ?_) _ f (fun k => ⟨M, hf k⟩) h
  rw [← norm_neg] at y
  simpa using norm_add_mul_le_ultrametric hr.le x y
end ProPGrothendieck.HyperbolicCurves
