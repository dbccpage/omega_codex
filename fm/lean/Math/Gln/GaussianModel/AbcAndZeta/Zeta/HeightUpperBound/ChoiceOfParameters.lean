import Gln.ForMathlib.Analysis.TensorPowerTrick
import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.Parameters
later_mathlib

open Filter Set NumberField FiltrationCone
open scoped NNReal

noncomputable section

namespace HeightUpperBound

variable (L : Type) [Field L] [NumberField L]

theorem eventually_exists_prime_not_dvd_discr : ∀ᶠ x : ℝ in atTop,
    ∃ Q : ℕ, Q.Prime ∧ ¬(Q : ℤ) ∣ discr L ∧ x ^ 3 < Q ∧ Q ≤ x ^ 4 := by
  filter_upwards [eventually_ge_atTop (5 + (discr L).natAbs : ℝ)] with x large
  have five_le : 5 ≤ x := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans large
  have le_cube : x ≤ x ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  obtain ⟨Q, prime, lt, le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul ⌊x ^ 3⌋₊ (Nat.floor_pos.2 (by linarith)).ne'
  replace lt : x ^ 3 < Q := (Nat.floor_lt (by positivity)).1 lt
  have discr_lt : 5 + (discr L).natAbs < Q := mod_cast (large.trans le_cube).trans_lt lt
  have le_pow : Q ≤ x ^ 4 := by
    grw [le, Nat.cast_mul, Nat.floor_le (by positivity)]
    norm_num
    nlinarith
  exact ⟨Q, prime, fun dvd => discr_ne_zero L
    (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by omega)), lt, le_pow⟩

theorem eventually_exists_heightBoundParameters [square : Fact (IsSquare (-1 : L))] :
    ∀ᶠ y : ℝ in atTop, ∀ n : ℕ, Real.exp y ≤ n → ∀ ϖ > 0, ∃ S : HeightBoundParameters L,
      S.ϖ = ϖ ∧ S.n = 16 * n ∧ ↑S.Q ∈ Icc y (y ^ 4) ∧ y * S.leastWeight ≤ S.upperEnd ∧
      S.heightPerWeight ≤ y * n ∧ Real.exp (y * n) ≤ S.Q ^ (S.R + 2 * S.n) ∧
      4 * S.δ ≤ 1 / (y ^ 5 * Real.exp (y / 64)) := by
  filter_upwards [eventually_ge_atTop 1000, eventually_exists_prime_not_dvd_discr L,
    Real.eventually_mul_log_le_rpow (64 * 10) one_pos]
    with y le_y ⟨Q, prime, not_dvd, lt_Q, Q_le⟩ log_le n le_n ϖ ϖ_pos
  obtain ⟨I, sq_eq⟩ := square.out
  have integral : IsIntegral ℤ I :=
    .of_pow two_pos (by simpa [sq, ← sq_eq] using isIntegral_one.neg)
  lift Q to ℕ+ using prime.pos
  rw [Real.rpow_one] at log_le
  have y_pos : 0 < y := by linarith
  have le_Q : y ≤ Q := (le_self_pow₀ (by linarith) three_ne_zero).trans lt_Q.le
  have log_Q_le : Real.log Q ≤ 4 * Real.log y := by simpa using Real.log_le_log (by positivity) Q_le
  have log_pos : 0 < 32 * Real.log Q := mul_pos (by norm_num) (Real.log_pos (by linarith))
  obtain ⟨w, mul_le, lt_mul⟩ : ∃ w : ℕ, w * (32 * Real.log Q) ≤ y ∧
      y < (w + 1) * (32 * Real.log Q) :=
    ⟨_, (le_div_iff₀ log_pos).1 (Nat.floor_le (by positivity)),
      (div_lt_iff₀ log_pos).1 (Nat.lt_floor_add_one _)⟩
  have two_le_w : 2 ≤ w := by
    by_contra! lt
    grw [Nat.le_of_lt_succ lt, Nat.cast_one] at lt_mul
    linarith
  have entropy_le : (2 * w + 5) * Real.log Q ≤ y := by linarith
  have pow_le_n := calc (Q ^ (6 * w) : ℝ)
    _ = Real.exp (6 * w * Real.log Q) := by
        rw [← Real.exp_log (x := Q ^ _) (by positivity), Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
    _ ≤ n := by grw [← le_n, show 6 * w * Real.log Q ≤ y by linarith]
  let S : HeightBoundParameters L :=
    { Q, w, ϖ, n := 16 * n, I := ⟨I, integral⟩, I_sq := Subtype.ext ((sq I).trans sq_eq.symm)
      prime, not_dvd, ϖ_pos, le_Q := le_y.trans le_Q, two_le_w, mul_log_le := entropy_le.trans le_Q
      pow_le_n := le_mul_of_one_le_of_le (by norm_num) (mod_cast pow_le_n) }
  refine ⟨S, rfl, rfl, ⟨le_Q, Q_le⟩, ?weight, ?price, ?cube, ?error⟩
  case weight =>
    have w_le : 2 * w ≤ y := by nlinarith [S.one_le_log_Q]
    have sq_le : y * y ≤ Q := by nlinarith
    calc y * S.leastWeight = y * (2 * w) / Q * S.upperEnd := by
          unfold HeightBoundParameters.leastWeight
          ring
      _ ≤ _ := by grw [w_le, sq_le, div_self (by positivity), one_mul]
  case price =>
    push_cast [HeightBoundParameters.heightPerWeight, S]
    linear_combination (n : ℝ) * mul_le
  case cube =>
    rw [← Real.le_log_iff_exp_le (by positivity), Real.log_pow]
    push_cast [S]
    linear_combination (n : ℝ) * lt_mul.le
  case error =>
    rw [← Real.log_le_log_iff (by positivity [S.δ_pos]) (by positivity)]
    calc Real.log (4 * S.δ) = Real.log 4 - w * Real.log Q := by
          simp [HeightBoundParameters.δ, S, Real.log_mul, sub_eq_add_neg]
      _ ≤ Real.log y - (y / 32 - 4 * Real.log y) := by
          linarith [Real.log_le_log four_pos (show 4 ≤ y by linarith)]
      _ ≤ -(5 * Real.log y + y / 64) := by linarith
      _ = Real.log (1 / (y ^ 5 * Real.exp (y / 64))) := by simp [Real.log_mul, y_pos.ne']

end HeightUpperBound
