import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalExpansion.LaurentShift
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
namespace DiscSeriesEvaluation
variable {κ B : Type} [Field κ] [NormedField B] [Algebra κ B] [CompleteSpace B] [IsUltrametricDist B]
  (hk : ∀ c : κ, ‖algebraMap κ B c‖ ≤ 1) {z : B} (hz : ‖z‖ < 1)
include hk hz

theorem summable_algebraMap_coeff_mul_pow (f : PowerSeries κ) : Summable fun n => algebraMap κ B (PowerSeries.coeff n f) * z ^ n := by
  refine Summable.of_norm_bounded (g := fun n => ‖z‖ ^ n) (summable_geometric_of_lt_one (norm_nonneg _) hz) ?_
  intro n
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hk _)

theorem summable_norm_algebraMap_coeff_mul_pow (f : PowerSeries κ) : Summable fun n => ‖algebraMap κ B (PowerSeries.coeff n f) * z ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) (summable_geometric_of_lt_one (norm_nonneg _) hz)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hk _)

def ev : PowerSeries κ →+* B where
  toFun f := ∑' n, algebraMap κ B (PowerSeries.coeff n f) * z ^ n
  map_one' := by
    rw [tsum_eq_single 0 (fun n hn => by simp [PowerSeries.coeff_one, hn])]
    simp
  map_mul' f g := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_norm_algebraMap_coeff_mul_pow hk hz f) (summable_norm_algebraMap_coeff_mul_pow hk hz g)]
    congr 1
    funext n
    rw [PowerSeries.coeff_mul, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [map_mul, ← hp, pow_add]; ring
  map_zero' := by simp
  map_add' f g := by
    simp only [map_add, add_mul]
    exact (summable_algebraMap_coeff_mul_pow hk hz f).tsum_add (summable_algebraMap_coeff_mul_pow hk hz g)

theorem ev_apply (f : PowerSeries κ) : ev hk hz f = ∑' n, algebraMap κ B (PowerSeries.coeff n f) * z ^ n := rfl

theorem ev_ne_zero (hk1 : ∀ c : κ, c ≠ 0 → ‖algebraMap κ B c‖ = 1) (hz0 : z ≠ 0) {f : PowerSeries κ} (hf : f ≠ 0) :
    ev hk hz f ≠ 0 := by
  have hex : ∃ n, PowerSeries.coeff n f ≠ 0 := by
    by_contra h
    apply hf
    ext n
    simpa using (not_exists.1 h n)
  set k := Nat.find hex with hkdef
  have hks : PowerSeries.coeff k f ≠ 0 := Nat.find_spec hex
  have hlt : ∀ n < k, PowerSeries.coeff n f = 0 := fun n hn => not_not.1 (Nat.find_min hex hn)
  set a : ℕ → B := fun n => algebraMap κ B (PowerSeries.coeff n f) * z ^ n with ha
  have hsum : HasSum a (ev hk hz f) := (summable_algebraMap_coeff_mul_pow hk hz f).hasSum
  have hsum' : HasSum (fun n => if n = k then 0 else a n) (ev hk hz f - a k) := by
    have h2 := hsum.sub (hasSum_ite_eq k (a k))
    have e : (fun n => if n = k then 0 else a n) = fun n => a n - if n = k then a k else 0 := by
      funext n; split_ifs with h <;> simp [h]
    rw [e]; exact h2
  have hz1 : 0 ≤ ‖z‖ := norm_nonneg _
  have hbd : ∀ n, ‖(if n = k then 0 else a n)‖ ≤ ‖z‖ ^ (k + 1) := by
    intro n
    split_ifs with h
    · simp
    · rcases lt_or_gt_of_ne h with h' | h'
      · simp [a, hlt n h']
      · simp only [a, norm_mul, norm_pow]
        calc ‖algebraMap κ B (PowerSeries.coeff n f)‖ * ‖z‖ ^ n ≤ 1 * ‖z‖ ^ n := mul_le_mul_of_nonneg_right (hk _) (pow_nonneg hz1 _)
          _ ≤ ‖z‖ ^ (k + 1) := by rw [one_mul]; exact pow_le_pow_of_le_one hz1 hz.le (by omega)
  have h3 := LaurentSeriesCauchyProduct.hs_le hsum' (pow_nonneg hz1 _) hbd
  intro h0
  rw [h0, zero_sub, norm_neg] at h3
  have hak : ‖a k‖ = ‖z‖ ^ k := by simp only [a, norm_mul, norm_pow, hk1 _ hks, one_mul]
  rw [hak] at h3
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have : ‖z‖ ^ (k + 1) < ‖z‖ ^ k := pow_lt_pow_right_of_lt_one₀ hzpos hz (by omega)
  linarith
end DiscSeriesEvaluation
end PadicSections.G.LocalCurveModels
