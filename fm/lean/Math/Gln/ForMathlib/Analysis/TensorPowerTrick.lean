import Gln.ForMathlib.Compatibility02.Lemmas

open Filter

theorem Real.eventually_mul_log_le_rpow (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, C * Real.log x ≤ x ^ ε := by
  filter_upwards [((isLittleO_log_rpow_atTop hε).const_mul_left C).eventuallyLE,
    eventually_ge_atTop 0] with x le nonneg
  exact (le_abs_self _).trans (le.trans_eq (abs_of_nonneg (Real.rpow_nonneg nonneg ε)))

theorem eventually_mul_log_add_le_mul (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, a * Real.log (n + 1) + b ≤ ε * n := by
  have succ := tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [succ.eventually (Real.eventually_mul_log_le_rpow (2 * a / ε) one_pos),
    succ.eventually_ge_atTop (2 * (b + ε) / ε)] with n log_le const_le
  rw [Real.rpow_one] at log_le
  field_simp at log_le const_le
  linarith

theorem le_of_frequently_nat_mul_le_add_log {a b c d : ℝ}
    (h : ∃ᶠ n : ℕ in atTop, n * a ≤ n * b + c + d * Real.log (n + 1)) : a ≤ b := by
  by_contra! hab
  obtain ⟨n, le, small⟩ :=
    (h.and_eventually (eventually_mul_log_add_le_mul d (c + 1) (sub_pos.2 hab))).exists
  linarith

theorem le_of_forall_nat_mul_le_add {a b c : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + c) : a ≤ b :=
  le_of_frequently_nat_mul_le_add_log (c := c) (d := 0) (.of_forall (by simpa using h))

theorem mul_log_eq_mul_log_of_pow_le_pow {a b : ℝ} {M N : ℕ} (hM : 0 < M) (hN : 1 < N)
    (le : ∀ k j : ℕ, M ^ k ≤ N ^ j → k * a ≤ j * b)
    (ge : ∀ j k : ℕ, N ^ j ≤ M ^ k → j * b ≤ k * a) :
    a * Real.log N = b * Real.log M := by
  have nonneg : 0 ≤ b := by simpa using le 0 1 (by simpa using hN.le)
  have near (k : ℕ) : |k * (a * Real.log N) - k * (b * Real.log M)| ≤ b * Real.log N := by
    obtain ⟨j, lower, upper⟩ := exists_nat_pow_near (Nat.one_le_pow k M hM) hN
    have log_ge : j * Real.log N ≤ k * Real.log M := by
      simpa using Real.log_le_log (by positivity) (Nat.cast_le.2 lower)
    have log_le : k * Real.log M ≤ (j + 1) * Real.log N := by
      simpa using Real.log_le_log (by positivity) (Nat.cast_le.2 upper.le)
    have value_le : k * a ≤ (j + 1) * b := mod_cast le k _ upper.le
    exact abs_le.2 ⟨by linear_combination Real.log N * ge j k lower + b * log_le,
      by linear_combination Real.log N * value_le + b * log_ge⟩
  apply le_antisymm <;>
    exact le_of_forall_nat_mul_le_add (c := b * Real.log N) fun k => by linarith [abs_le.1 (near k)]

theorem le_of_eventually_mul_sq_le {a b : ℝ} (c d : ℝ)
    (h : ∀ᶠ n : ℕ in atTop, a * n ^ 2 ≤ b * n ^ 2 + c * n + d) : a ≤ b := by
  refine le_of_frequently_nat_mul_le_add_log (c := c + |d|) (d := 0) (Eventually.frequently ?_)
  filter_upwards [h, (eventually_ge_atTop (1 : ℝ)).natCast_atTop] with n le one_le
  nlinarith [le_abs_self d, abs_nonneg d]

theorem le_of_forall_pow_le_pow_mul_exp {x y c d : ℝ} (hy : 0 ≤ y)
    (h : ∀ n : ℕ, x ^ n ≤ y ^ n * Real.exp (c + d * Real.log (n + 1))) : x ≤ y := by
  obtain hx | hx := le_or_gt x 0
  · exact hx.trans hy
  have y_pos : 0 < y := hy.lt_of_ne fun zero => hx.not_ge (by simpa [← zero] using h 1)
  rw [← Real.log_le_log_iff hx y_pos]
  refine le_of_frequently_nat_mul_le_add_log (c := c) (d := d) (.of_forall fun n => ?_)
  simpa [Real.log_mul, y_pos.ne', add_assoc] using Real.log_le_log (by positivity) (h n)

theorem Real.le_of_forall_lt_exp {a b : ℝ} (hb : 0 ≤ b) (h : ∀ x, b < exp x → a ≤ exp x) : a ≤ b :=
  le_of_forall_gt_imp_ge_of_dense fun y lt => by
    simpa only [exp_log (hb.trans_lt lt), lt, forall_const] using h (log y)
