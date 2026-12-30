import Gln.GaussianModel.FiniteCovers.Algebraicity.TameNumbers.Defs

namespace FiniteCoverTheory.DivisibilityMarkings
open Filter Real Finset Chebyshev Topology
open scoped Nat ArithmeticFunction.vonMangoldt

private theorem log_factorial {n N : ℕ} (h : n ≤ N) : log n ! = ∑ d ∈ Ioc 0 N, Λ d * (n / d : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity), ih (by omega), add_comm,
      ← ArithmeticFunction.vonMangoldt_sum]
    simp only [Nat.succ_div, Nat.cast_add, mul_add, sum_add_distrib, add_right_inj, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      mul_ite, mul_one, mul_zero, ← sum_filter]
    congr 1
    ext d
    simpa using fun k : d ∣ n + 1 => ⟨Nat.pos_of_dvd_of_pos k n.succ_pos, (Nat.le_of_dvd n.succ_pos k).trans h⟩

private noncomputable def E (m : ℕ) : ℝ := log (6 * m)! + log m ! - log (3 * m)! - 2 * log (2 * m)!

private theorem E_bounds (m : ℕ) : ψ (6 * m : ℕ) ≤ E m + ψ (2 * m : ℕ) ∧ E m ≤ ψ (6 * m : ℕ) := by
  have e : E m = ∑ d ∈ Ioc 0 (6 * m), Λ d * (6 * m / d + m / d - (3 * m / d + 2 * (2 * m / d)) : ℤ) := by
    simp (disch := omega) only [E, log_factorial (N := 6 * m), mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [show (6 * m / d + m / d - (3 * m / d + 2 * (2 * m / d)) : ℤ) = (6 * m / d + m / d : ℕ) - (3 * m / d + 2 * (2 * m / d) : ℕ) by
      push_cast; rfl, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    push_cast
    ring
  have k (d : ℕ) : (3 * m / d : ℤ) = 6 * m / d / 2 ∧ (2 * m / d : ℤ) = 6 * m / d / 3 ∧ (m / d : ℤ) = 6 * m / d / 6 := by
    norm_cast
    simp only [Nat.div_right_comm _ d]
    refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> omega
  have two : Ioc 0 (2 * m) = {d ∈ Ioc 0 (6 * m) | d ≤ 2 * m} := by grind
  simp only [e, psi, Nat.floor_natCast, two, sum_filter, ← sum_add_distrib]
  constructor <;> refine sum_le_sum fun d h => ?_ <;> obtain ⟨a, b, c⟩ := k d <;> have pos := ArithmeticFunction.vonMangoldt_nonneg (n := d)
  · split_ifs with le
    · exact le_add_of_nonneg_left (mul_nonneg pos (Int.cast_nonneg (by omega)))
    · rw [mem_Ioc] at h
      have : (2 * m / d : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
      have : 1 ≤ (6 * m / d : ℤ) := Int.le_ediv_of_mul_le (by omega) (by omega)
      rw [add_zero]
      exact le_mul_of_one_le_right pos (Int.cast_one_le_of_pos (by omega))
  · exact mul_le_of_le_one_right pos (Int.cast_one (R := ℝ) ▸ Int.cast_le.2 (by omega))

private theorem tendsto_E : Tendsto (fun m => E m / m) atTop (𝓝 (2 * log 2 + 3 * log 3)) := by
  have k {c : ℕ} (h : 0 < c) := (Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)).comp (tendsto_id.const_mul_atTop' h)
  have one := Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)
  have a := (((((k (c := 6) (by simp)).add one).sub (k three_pos)).sub ((k two_pos).const_mul 2)).sub_const (log 2)).div_atTop
    tendsto_natCast_atTop_atTop
  have := (a.sub ((isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop).div_const 2)).add_const
    (2 * log 2 + 3 * log 3)
  rw [zero_div, sub_zero, zero_add] at this
  refine this.congr' ((eventually_gt_atTop 0).mono fun m pos => ?_)
  have six : log 6 = log 2 + log 3 := by rw [← log_mul] <;> norm_num
  simp (disch := positivity) only [Function.comp, id, Stirling.log_stirlingSeq_formula, E, Nat.cast_mul, Nat.cast_ofNat, log_mul, log_div,
    log_exp, six]
  field

private theorem theta_gap : ∀ᶠ x in atTop, x / 50 + θ x ≤ θ (1.6 * x) := by
  have t := tendsto_E
  have hc : 3 ≤ 2 * log 2 + 3 * log 3 := by linarith [log_two_gt_d9, log_le_log two_pos (by norm_num : (2 : ℝ) ≤ 3)]
  generalize 2 * log 2 + 3 * log 3 = c at t hc
  obtain ⟨M, near⟩ := eventually_atTop.1 <| show ∀ᶠ m : ℕ in atTop, 0.99 * c * m ≤ E m ∧ E m ≤ 1.01 * c * m by
    filter_upwards [t.eventually_const_le (u := 0.99 * c) (by linarith), t.eventually_le_const (u := 1.01 * c) (by linarith),
      eventually_gt_atTop 0] with m a b p using ⟨(le_div_iff₀ (by positivity)).1 a, (div_le_iff₀ (by positivity)).1 b⟩
  obtain ⟨C, upper⟩ : ∃ C, ∀ n : ℕ, ψ n ≤ 0.255 * c * n + C := by
    refine ⟨ψ (6 * M + 800 : ℕ), fun n => ?_⟩
    induction n using Nat.strong_induction_on with | _ n ih
    rcases le_total n (6 * M + 800) with h | h
    · exact le_add_of_nonneg_of_le (by positivity) (psi_mono (Nat.cast_le.2 h))
    obtain ⟨m, a, b, d, e⟩ : ∃ m, n ≤ 6 * m ∧ M ≤ m ∧ 2 * m < n ∧ 1520 * m ≤ 255 * n := ⟨(n + 5) / 6, by omega⟩
    rify at e
    grw [psi_mono (Nat.cast_le.2 a), (E_bounds m).1, (near m b).2, ih _ d]
    push_cast
    nlinarith
  obtain ⟨D, sq⟩ := psi_sub_theta_le_mul_sqrt
  filter_upwards [eventually_ge_atTop (6 * M : ℝ), eventually_ge_atTop (1000 * (C + c)), eventually_ge_atTop 0,
    (tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1.6))).eventually_ge_atTop (1000 * D)]
    with x a b pos (d : _ ≤ √(1.6 * x))
  have lo := (near ⌊1.6 * x / 6⌋₊ (Nat.le_floor (by linarith))).1.trans <| (E_bounds _).2.trans <|
    psi_mono (b := 1.6 * x) (by push_cast; linarith [Nat.floor_le (a := 1.6 * x / 6) (by positivity)])
  have hi := (theta_le_psi x).trans ((psi_eq_psi_coe_floor x).trans_le (upper _))
  have c₀ : 0 ≤ c := by positivity
  linarith [sq (1.6 * x), mul_le_mul_of_nonneg_right d (sqrt_nonneg (1.6 * x)), mul_self_sqrt (by positivity : 0 ≤ 1.6 * x),
    mul_le_mul_of_nonneg_left (Nat.floor_le pos) c₀, mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (1.6 * x / 6)).le c₀,
    mul_le_mul_of_nonneg_right hc pos]

theorem Index.card_window : ∀ᶠ L in atTop, exp L ≤ 2 ^ 7 * ((window L).card * L) ∧ (window L).card * L ≤ 2 ^ 7 * exp L := by
  filter_upwards [tendsto_exp_atTop.eventually theta_gap, eventually_ge_atTop 1] with L gap one
  have mem {p : ℕ} {y : ℝ} : p ∈ Nat.primesLE ⌊exp y⌋₊ ↔ log p ≤ y ∧ p.Prime :=
    Nat.mem_primesLE.trans <| and_congr_left fun h => by
      rw [Nat.le_floor_iff (exp_nonneg y), log_le_iff_le_exp (Nat.cast_pos.2 h.pos)]
  have half : exp (1 / 2) * exp (1 / 2) = exp 1 := by rw [← exp_add, add_halves]
  have pos := exp_pos L
  constructor
  · have a : θ (1.6 * exp L) ≤ θ (exp (L + 1 / 2)) := theta_mono <| by
      rw [exp_add, mul_comm]
      gcongr
      nlinarith [exp_one_gt_d9, exp_pos (1 / 2)]
    have b : θ (exp (L + 1 / 2)) - θ (exp L) ≤ ∑ p ∈ window L, log p := by
      rw [theta_eq_sum_primesLE, theta_eq_sum_primesLE, ← sum_sdiff_eq_sub fun p h => mem.2 ((mem.1 h).imp_left fun _ => by linarith)]
      refine sum_le_sum_of_subset_of_nonneg (fun p => ?_) fun _ _ _ => log_natCast_nonneg _
      rw [Finset.mem_sdiff, mem, mem, Index.mem_window]
      exact fun h => ⟨h.1.2, le_of_not_ge fun k => h.2 ⟨k, h.1.2⟩, h.1.1⟩
    have c := sum_le_card_nsmul (window L) (log ·) (2 * L) fun p h => by linarith [(Index.mem_window.1 h).2.2]
    rw [nsmul_eq_mul] at c
    linarith
  · have a := card_nsmul_le_sum (window L) (log ·) L fun p h => (Index.mem_window.1 h).2.1
    have b : ∑ p ∈ window L, log p ≤ θ (exp (L + 1)) := theta_eq_sum_primesLE _ ▸ sum_le_sum_of_subset_of_nonneg
      (fun p h => mem.2 ⟨by linarith [(Index.mem_window.1 h).2.2], (Index.mem_window.1 h).1⟩) fun _ _ _ => log_natCast_nonneg _
    grw [← nsmul_eq_mul, a, b, theta_le_log4_mul_x (exp_nonneg _), log_le_self (by simp), exp_add, exp_one_lt_d9]
    linarith

end FiniteCoverTheory.DivisibilityMarkings
