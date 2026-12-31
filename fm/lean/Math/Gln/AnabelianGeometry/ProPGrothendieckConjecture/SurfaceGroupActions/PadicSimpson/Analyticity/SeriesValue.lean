import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.CharacterInversion

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open PowerSeries Filter ProPGrothendieck.SeriesGrowthTranscendence
variable {C : Type} [NormedField C]
def powerSeriesValue (f : C⟦X⟧) (z : C) : C := ∑' k, coeff k f * z ^ k
def powerSeriesTail (K : ℕ) (f : C⟦X⟧) : C⟦X⟧ := mk fun j => coeff (j + K) f
def truncatedSeriesCoordinate (K : ℕ) (z : C) (i : ℕ) (f : C⟦X⟧) : C := if i < K then coeff i f else powerSeriesValue (powerSeriesTail K f) z
def affineMultiplicationMatrix (K : ℕ) (z : C) (n : ℕ) (e c : C⟦X⟧) : Matrix (Fin (K + 2)) (Fin (n + 1)) C := Matrix.of fun i j =>
  if (i : ℕ) ≤ K then truncatedSeriesCoordinate K z i (if (j : ℕ) < n then e * X ^ (j : ℕ) else c) else if (j : ℕ) < n then 0 else 1
variable {f g e c : C⟦X⟧} {M N : ℝ} {z : C}
theorem norm_coeff_mul_pow_le₂ (h : Bd 1 M f) (k : ℕ) : ‖coeff k f * z ^ k‖ ≤ M * ‖z‖ ^ k := by
  rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_right (by simpa using h k) (by positivity)
theorem summable_norm_coeff_mul_pow₃ (h : Bd 1 M f) (hz : ‖z‖ < 1) : Summable fun k => ‖coeff k f * z ^ k‖ :=
  .of_nonneg_of_le (fun _ => norm_nonneg _) (norm_coeff_mul_pow_le₂ h) ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left M)
theorem bd_seriesTail (h : Bd 1 M f) (K : ℕ) : Bd 1 M (powerSeriesTail K f) := fun k => by simpa [powerSeriesTail] using h (k + K)
theorem seriesTail_X_pow_mul (K : ℕ) (g : C⟦X⟧) : powerSeriesTail K (X ^ K * g) = g := by ext j; simp [powerSeriesTail, coeff_X_pow_mul]
theorem seriesTail_succ (K : ℕ) (f : C⟦X⟧) : powerSeriesTail K f = coeff K f • 1 + X * powerSeriesTail (K + 1) f := by
  ext j; rcases j with _ | j
  · simp [powerSeriesTail]
  · simp [powerSeriesTail, coeff_succ_X_mul, coeff_one, add_assoc, add_comm 1 K]
theorem coeff_bound_X_pow (j : ℕ) : Bd 1 1 (X ^ j : C⟦X⟧) := fun k => by rw [coeff_X_pow]; split_ifs <;> simp
theorem seriesValue_at_zero (f : C⟦X⟧) : powerSeriesValue f 0 = coeff 0 f := by
  rw [powerSeriesValue, tsum_eq_single 0 fun k hk => by simp [hk]]; simp
theorem seriesValue_X_pow (j : ℕ) : powerSeriesValue (X ^ j) z = z ^ j := by
  rw [powerSeriesValue, tsum_eq_single j fun k hk => by simp [coeff_X_pow, hk]]; simp [coeff_X_pow]
theorem series_rd_smul (K i : ℕ) (a : C) (f : C⟦X⟧) : truncatedSeriesCoordinate K z i (a • f) = a * truncatedSeriesCoordinate K z i f := by
  unfold truncatedSeriesCoordinate; split_ifs
  · simp
  · simp only [powerSeriesValue, powerSeriesTail, coeff_mk, map_smul, smul_eq_mul, mul_assoc, tsum_mul_left]
theorem series_rd_zero (K i : ℕ) : truncatedSeriesCoordinate K z i 0 = 0 := by simpa using series_rd_smul (z := z) K i 0 0
theorem series_rd_at_zero_eq_coeff {K i : ℕ} (h : i ≤ K) (f : C⟦X⟧) : truncatedSeriesCoordinate K 0 i f = coeff i f := by
  unfold truncatedSeriesCoordinate; split_ifs with k
  · rfl
  · rw [seriesValue_at_zero, show i = K by omega]; simp [powerSeriesTail]
theorem series_rd_order_zero_eq_seriesValue (i : ℕ) (f : C⟦X⟧) : truncatedSeriesCoordinate 0 z i f = powerSeriesValue f z := by simp [truncatedSeriesCoordinate, powerSeriesValue, powerSeriesTail]
theorem series_rd_X_pow {K i j : ℕ} (h : i ≤ K) (h' : j ≤ K) : truncatedSeriesCoordinate K z i (X ^ j) = if i = j then 1 else 0 := by
  unfold truncatedSeriesCoordinate; split_ifs with k l l
  · simp [l]
  · simp [coeff_X_pow, l]
  · obtain rfl : j = K := by omega
    rw [← mul_one (X ^ j), seriesTail_X_pow_mul, ← pow_zero X, seriesValue_X_pow, pow_zero]
  · have : powerSeriesTail K (X ^ j : C⟦X⟧) = 0 := by ext m; simp [powerSeriesTail, coeff_X_pow]; omega
    simp [this, powerSeriesValue]
theorem affineMultiplicationMatrix_one (K : ℕ) : affineMultiplicationMatrix K z (K + 1) 1 0 = 1 := by
  ext i j
  have := i.2; have := j.2
  simp only [affineMultiplicationMatrix, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff, one_mul]
  by_cases a : (i : ℕ) ≤ K <;> by_cases b : (j : ℕ) < K + 1 <;> simp only [a, b, if_true, if_false]
  · exact series_rd_X_pow a (by omega)
  · rw [series_rd_zero, if_neg (by omega)]
  · rw [if_neg (by omega)]
  · rw [if_pos (by omega)]
variable [IsUltrametricDist C]
theorem norm_series_rd_le (h : Bd 1 M f) (hz : ‖z‖ < 1) (K i : ℕ) : ‖truncatedSeriesCoordinate K z i f‖ ≤ M := by
  unfold truncatedSeriesCoordinate; split_ifs
  · simpa using h i
  · exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (nonneg_of_series_bounded h) fun k =>
      (norm_coeff_mul_pow_le₂ (bd_seriesTail h K) k).trans (mul_le_of_le_one_right (nonneg_of_series_bounded h) (pow_le_one₀ (norm_nonneg _) hz.le))
variable [CompleteSpace C]
omit [IsUltrametricDist C] in
theorem seriesValue_mul (h : Bd 1 M f) (k : Bd 1 N g) (hz : ‖z‖ < 1) : powerSeriesValue (f * g) z = powerSeriesValue f z * powerSeriesValue g z := by
  refine Eq.trans ?_ (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (f := fun k => coeff k f * z ^ k) (g := fun k => coeff k g * z ^ k) (summable_norm_coeff_mul_pow₃ h hz) (summable_norm_coeff_mul_pow₃ k hz)).symm
  refine tsum_congr fun n => ?_
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [← (by simpa using hq : q.1 + q.2 = n)]; ring
omit [IsUltrametricDist C] in
theorem series_rd_add (h : Bd 1 M f) (k : Bd 1 N g) (hz : ‖z‖ < 1) (K i : ℕ) : truncatedSeriesCoordinate K z i (f + g) = truncatedSeriesCoordinate K z i f + truncatedSeriesCoordinate K z i g := by
  unfold truncatedSeriesCoordinate; split_ifs
  · simp
  · rw [powerSeriesValue, powerSeriesValue, powerSeriesValue, ← (summable_norm_coeff_mul_pow₃ (bd_seriesTail h K) hz).of_norm.tsum_add (summable_norm_coeff_mul_pow₃ (bd_seriesTail k K) hz).of_norm]
    simp [powerSeriesTail, add_mul]
theorem truncatedSeriesCoordinate_mul_eq_sum_add (h : Bd 1 M e) (k : Bd 1 N f) (hz : ‖z‖ < 1) (L i K : ℕ) :
    truncatedSeriesCoordinate L z i (e * f) = ∑ j ∈ Finset.range K, truncatedSeriesCoordinate L z i (e * X ^ j) * coeff j f + truncatedSeriesCoordinate L z i (e * X ^ K * powerSeriesTail K f) := by
  induction K with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, mul_one]; congr 2; ext; simp [powerSeriesTail]
  | succ K ih =>
    have b := fun j => series_bounded_mul zero_le_one h (coeff_bound_X_pow j)
    rw [ih, Finset.sum_range_succ, add_assoc, seriesTail_succ, mul_add, mul_smul_comm, mul_one, ← mul_assoc, mul_assoc e, ← pow_succ,
      series_rd_add (series_bounded_smul _ (b K)) (series_bounded_mul zero_le_one (b _) (bd_seriesTail k _)) hz, series_rd_smul, mul_comm (coeff K f)]
theorem truncatedSeriesCoordinate_mul_eq_sum_key {w : C} {L K : ℕ} (h : Bd 1 M e) (k : Bd 1 N f) (hw : ‖w‖ < 1) (r : L ≤ K ∧ w = z ∨ L < K ∧ w = 0) (i : ℕ) :
    truncatedSeriesCoordinate L w i (e * f) = ∑ j : Fin (K + 1), truncatedSeriesCoordinate L w i (e * X ^ (j : ℕ)) * truncatedSeriesCoordinate K z j f := by
  rw [truncatedSeriesCoordinate_mul_eq_sum_add h k hw L i K, Fin.sum_univ_eq_sum_range (fun j => truncatedSeriesCoordinate L w i (e * X ^ j) * truncatedSeriesCoordinate K z j f), Finset.sum_range_succ]
  congr 1
  · exact Finset.sum_congr rfl fun j hj => by rw [truncatedSeriesCoordinate.eq_1 K, if_pos (Finset.mem_range.1 hj)]
  obtain ⟨m, rfl⟩ : ∃ m, K = L + m := ⟨K - L, by omega⟩
  rw [truncatedSeriesCoordinate.eq_1 (L + m), if_neg (lt_irrefl _), show e * X ^ (L + m) = X ^ L * (X ^ m * e) by ring, mul_assoc]
  unfold truncatedSeriesCoordinate; split_ifs with a
  · simp [coeff_X_pow_mul', a.not_ge]
  rw [seriesTail_X_pow_mul, seriesTail_X_pow_mul, seriesValue_mul (series_bounded_mul zero_le_one (coeff_bound_X_pow m) h) (bd_seriesTail k _) hw]
  rcases r with ⟨-, rfl⟩ | ⟨r, rfl⟩
  · rfl
  · rw [seriesValue_at_zero (X ^ m * e), coeff_X_pow_mul', if_neg (by omega), zero_mul, zero_mul]
theorem affineMultiplicationMatrix_mul {w : C} {L K n : ℕ} {M' N' : ℝ} (h : Bd 1 M e) (k : Bd 1 N c) (h' : Bd 1 M' f) (k' : Bd 1 N' g) (hw : ‖w‖ < 1) (r : L ≤ K ∧ w = z ∨ L < K ∧ w = 0) :
    affineMultiplicationMatrix L w (K + 1) e c * affineMultiplicationMatrix K z n f g = affineMultiplicationMatrix L w n (e * f) (c + e * g) := by
  ext i j
  have u : ∀ m : Fin (K + 1), (m : ℕ) ≤ K := fun m => Nat.lt_succ_iff.1 m.2
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [affineMultiplicationMatrix, Matrix.of_apply, Fin.val_castSucc, Fin.val_last, Fin.is_lt, u, if_true, lt_irrefl, if_false, Nat.not_succ_le_self]
  by_cases a : (i : ℕ) ≤ L <;> by_cases b : (j : ℕ) < n <;> simp only [a, b, if_true, if_false]
  · rw [mul_assoc, truncatedSeriesCoordinate_mul_eq_sum_key h (series_bounded_mul zero_le_one h' (coeff_bound_X_pow _)) hw r, mul_zero, add_zero]
  · rw [series_rd_add k (series_bounded_mul zero_le_one h k') hw, truncatedSeriesCoordinate_mul_eq_sum_key h k' hw r, mul_one, add_comm]
  · simp
  · simp
theorem am_norm {K : ℕ} (h : Bd 1 M (e - 1)) (k : Bd 1 M c) (hz : ‖z‖ < 1) (i j) : ‖(affineMultiplicationMatrix K z (K + 1) e c - 1) i j‖ ≤ M := by
  rw [← affineMultiplicationMatrix_one (z := z) K]
  simp only [affineMultiplicationMatrix, Matrix.of_apply, Matrix.sub_apply]
  split_ifs
  · have b := series_bounded_mul zero_le_one h (coeff_bound_X_pow j)
    rw [show e * X ^ (j : ℕ) = (e - 1) * X ^ (j : ℕ) + X ^ (j : ℕ) by ring, series_rd_add b (coeff_bound_X_pow _) hz, one_mul, add_sub_cancel_right]
    simpa using norm_series_rd_le b hz K i
  · rw [series_rd_zero, sub_zero]; exact norm_series_rd_le k hz K i
  all_goals simpa using nonneg_of_series_bounded k
end ProPGrothendieck.PadicSimpsonCocycles
