import Gln.ForMathlib.NumberField.Approximation.Strong
import Gln.ForMathlib.NumberField.Prime.Counting
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Module Function Real IsDedekindDomain

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {r : Place K → ℝ}

theorem exists_natCast_log_mem_Ioc_coprime {Y : ℝ} (large : logDegreeRootDiscr K ≤ Y)
    (nonneg : ∀ w, 0 ≤ r w) (average_le : placeAverage r ≤ exp Y)
    (hr : r.HasFiniteSupport := by fun_prop) :
    ∃ q : ℕ, log q ∈ Set.Ioc (2 * Y) (4 * Y) ∧ ∀ w, w.abs q < 1 → r w < w.valueGroupStep := by
  obtain ⟨T, finite, count_le, small⟩ := exists_truncatedCount_le_lt_valueGroupStep nonneg
  have few : OutsideFewPrimes (finrank ℚ K * exp Y) fun q ↦ ∀ v ∈ T, v.residueChar ≠ q :=
    (outsideFewPrimes_residueChar_ne finite).mono (by grw [count_le, average_le]) fun _ ↦ id
  have one_le : (1 : ℝ) ≤ finrank ℚ K := mod_cast finrank_pos
  have room : 2 ^ 7 * (finrank ℚ K * exp Y) ≤ exp (2 * Y) := le_exp_of_log_le <|
    calc _ = 7 * log 2 + (log (finrank ℚ K) + Y) := by simp [log_mul, finrank_pos.ne']
      _ ≤ 2 * Y := by
          linarith [logDegreeRootDiscr.eq_def K, logRootDiscr_nonneg K, log_two_lt_d9,
            log_nonneg one_le]
  have one_le_mul : 1 ≤ finrank ℚ K * exp Y := one_le_mul_of_one_le_of_one_le one_le
    (one_le_exp (by linarith [one_le_logDegreeRootDiscr K]))
  obtain ⟨q, prime, ⟨lt_q, q_le⟩, avoids⟩ :=
    few.exists_prime_mem_Ioc_sq (x := exp (2 * Y)) (by linarith) (by linarith)
  have pos : (0 : ℝ) < q := mod_cast prime.pos
  have log_le : log q ≤ 2 * (2 * Y) := by simpa using log_le_log pos q_le
  refine ⟨q, ⟨(lt_log_iff_exp_lt pos).2 lt_q, by linarith⟩, ?_⟩
  rintro (v | v) above
  · simp [prime.ne_zero] at above
  refine small v fun mem ↦ above.ne ?_
  rw [Place.abs_finite_eq_one_iff, v.valuation_natCast_eq_one_iff,
    Nat.prime_dvd_prime_iff_eq v.residueChar_prime prime]
  exact avoids v mem

theorem Place.log_abs_sub_mem_Icc_of_abs_sub_le (w : Place K) {u : K} {c : Kˣ}
    (near : w.abs (u - c) ≤ exp (log (w.abs c) - (w.valueGroupStep + w.arch))) :
    u ≠ 0 ∧ log (w.abs u) - log (w.abs c) ∈ Set.Icc (-w.arch : ℝ) w.arch := by
  obtain ⟨t, rfl⟩ : ∃ t, u = t * c := ⟨u / c, by simp⟩
  replace near : w.abs (t - 1) ≤ exp (-(w.valueGroupStep + w.arch)) := by
    simpa [← sub_one_mul, sub_eq_neg_add (log _), exp_add, exp_log] using near
  have size : w.abs t ∈ Set.Icc (exp (-w.arch)) (exp w.arch) := by
    obtain w | v := w
    ·
      obtain ⟨lower, upper⟩ : -exp (-1) ≤ w t - 1 ∧ w t - 1 ≤ exp (-1) := by
        simpa using! abs_le.1 ((w.1.abs_abv_sub_le_abv_sub t 1).trans near)
      have half := exp_neg_one_lt_half
      simpa using ⟨by linarith, by linarith [exp_one_gt_two]⟩
    ·
      simpa using (isNonarchimedean_abs_finite v).add_eq_right_of_lt (b := 1)
        (fun a ↦ map_neg_eq_map _ a) (near.trans_lt (by simp [valueGroupStep_finite_pos]))
  have ne : t ≠ 0 := w.abs.pos_iff.1 ((exp_pos _).trans_le size.1)
  simpa [← le_log_iff_exp_le, ← log_le_iff_le_exp, log_mul, ne] using size

theorem exists_neg_log_abs_sub_div_mem_Ioc [HasBasesInIntervals K] (hr : r.HasFiniteSupport)
    (nonneg : ∀ w, 0 ≤ r w) (mem : ∀ w, r w ∈ w.valueGroup) {n : ℕ} (hn : 0 < n) :
    ∃ u : Kˣ, absLogHeight₁ u.val ≤ 6 * placeAverage r + 10 * logDegreeRootDiscr K ∧
      ∀ w, r w ≠ 0 → -log (w.abs u) - r w / n ∈ Set.Ioc 0 (w.valueGroupStep + w.arch * 4) := by
  let T := support r ∪ .range .infinite
  have hT : T.Finite := hr.union (Set.finite_range _)
  have step_le (w) (hw : w ∈ T) : w.valueGroupStep ≤ r w :=
    hw.elim (w.valueGroupStep_le (mem w) ∘ (nonneg w).lt_of_ne') fun ⟨_, eq⟩ ↦ eq ▸ nonneg _
  choose c order_pos order_le using fun w : Place K ↦
    w.exists_neg_log_abs_sub_mem_Ioc (r w / n + w.arch)
  set φ := logDegreeRootDiscr K
  have one_le : 1 ≤ φ := one_le_logDegreeRootDiscr K
  have average_nonneg := placeAverage_nonneg nonneg
  set Y := (6 * placeAverage r + 10 * φ) / 4 with Y_eq
  obtain ⟨q, ⟨lt_log, log_le⟩, coprime⟩ := exists_natCast_log_mem_Ioc_coprime (Y := Y)
    (by linarith) nonneg (by linarith [add_one_le_exp Y])
  let pole (w : Place K) := log⁺ (w.abs (q : K)⁻¹)
  have finite_pole : HasFiniteSupport pole := Place.hasFiniteSupport_posLog_abs _
  have pole_eq (w) (hw : w ∈ T) : pole w = 0 := by
    simpa [pole, posLog_eq_zero_iff, GeneralLemmas.abs_apply] using
      inv_le_one_of_one_le₀ (not_lt.1 (mt (coprime w) (step_le w hw).not_gt))
  have pole_average : placeAverage pole = log q := by
    rw [← absLogHeight₁_eq_placeAverage, absLogHeight₁_inv, absLogHeight₁_natCast]
  let ρ (w) := pole w + T.indicator (fun w ↦ log (w.abs (c w)) - (w.valueGroupStep + w.arch)) w
  have finite : HasFiniteSupport ρ := finite_pole.add (hT.subset Set.support_indicator_subset)
  have ρ_mem (w) : ρ w ∈ w.valueGroup := add_mem (max_rec' _ (zero_mem _) (w.log_abs_mem _)) <| by
    have arch_mem : (w.arch : ℝ) ∈ w.valueGroup := by simpa using w.arch_mul_mem 1
    by_cases hw : w ∈ T <;> simp [hw, add_mem, sub_mem, arch_mem]
  have le_ρ (w) : pole w - (3 * r w + w.arch * 3) ≤ ρ w := by
    by_cases hw : w ∈ T
    · simp only [ρ, Set.indicator_of_mem hw]
      linarith [order_le w, step_le w hw, div_le_self (nonneg w) (Nat.one_le_cast.2 hn)]
    · simpa [ρ, hw] using by positivity [nonneg w]
  have volume : φ ≤ placeAverage ρ := by
    grw [← placeAverage_mono le_ρ, placeAverage_sub, placeAverage_add, placeAverage_const_mul,
      placeAverage_arch_mul, pole_average]
    linarith
  let centre := T.indicator fun w ↦ (c w : K)
  have few : (Set.range centre).Finite :=
    ((hT.image centre).insert 0).subset (by grind [Set.indicator])
  obtain ⟨u, near⟩ : ∃ u : K, ∀ w : Place K, w.abs (u - centre w) ≤ exp (ρ w) :=
    exists_abs_sub_le_exp finite ρ_mem volume few
  have size (w) (hw : w ∈ T) :
      u ≠ 0 ∧ log (w.abs u) - log (w.abs (c w)) ∈ Set.Icc (-w.arch : ℝ) w.arch :=
    w.log_abs_sub_mem_Icc_of_abs_sub_le (by simpa [centre, ρ, hw, pole_eq w hw] using near w)
  lift u to Kˣ using (size _ (.inr ⟨Classical.arbitrary _, rfl⟩)).1.isUnit
  have order (w) (hw : w ∈ T) :
      -log (w.abs u) - r w / n ∈ Set.Ioc 0 (w.valueGroupStep + w.arch * 4) := by
    obtain ⟨-, lower, upper⟩ := size w hw
    exact ⟨by linarith [order_pos w], by linarith [order_le w]⟩
  have abs_le (w : Place K) : w.abs u ≤ exp (pole w) := by
    by_cases hw : w ∈ T
    · exact le_exp_of_log_le <| by
        linarith [(order w hw).1, pole_eq w hw, div_nonneg (nonneg w) n.cast_nonneg]
    · simpa [centre, ρ, hw] using near w
  refine ⟨u, ?_, fun w hw ↦ order w (.inl hw)⟩
  grw [absLogHeight₁_le_placeAverage (fun _ ↦ posLog_nonneg) abs_le, pole_average, log_le]
  linarith

theorem Place.exists_sub_mul_mem_Icc (w : Place K) {l y : ℝ} {r : ℕ} (hl : l ∈ w.valueGroup)
    (hy : y ∈ w.valueGroup) (lt : |l| < r * y) :
    ∃ k : Set.Icc (-r : ℤ) r, (0 ≤ l → 0 ≤ k.1) ∧ l - k * y ∈ Set.Icc 0 (y - w.valueGroupStep) := by
  have y_pos : 0 < y := pos_of_mul_pos_right ((abs_nonneg l).trans_lt lt) r.cast_nonneg
  obtain ⟨k, nonneg, rest_lt⟩ : ∃ k : ℤ, 0 ≤ l - k * y ∧ l - k * y < y := by
    simpa using (existsUnique_sub_zsmul_mem_Ico y_pos l 0).exists
  obtain ⟨lower, upper⟩ := abs_lt.1 lt
  have lt_k : (-r : ℝ) < k + 1 := lt_of_mul_lt_mul_right (by linarith) y_pos.le
  have k_le : (k : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith) y_pos
  have pos (hl : 0 ≤ l) : (0 : ℝ) < k + 1 := pos_of_mul_pos_left (by linarith) y_pos.le
  exact ⟨⟨k, Int.le_of_lt_add_one (mod_cast lt_k), mod_cast k_le⟩,
    fun hl ↦ Int.le_of_lt_add_one (mod_cast pos hl),
    nonneg, w.le_sub_valueGroupStep (sub_mem hl (AddSubgroup.int_mul_mem k hy)) hy rest_lt⟩

theorem Place.exists_forall_abs_mem_Icc (w : Place K) (μ : ℝ) {N : ℕ} (pos : 0 < N) :
    ∃ t₀ t : K, ∀ a ≠ 0, |log (w.abs a)| ≤ μ →
      ∃ e ≤ 2 * N, w.abs (t₀ * t ^ e * a) ∈ Set.Icc (exp (-(μ / N + w.arch))) 1 := by
  obtain ⟨t, lt, t_le⟩ := w.exists_neg_log_abs_sub_mem_Ioc (μ / N)
  set y := -log (w.abs t)
  refine ⟨t.val⁻¹ ^ N, t, fun a ne le ↦ ?_⟩
  set l := -log (w.abs a)
  have l_lt : |l| < N * y := by grw [abs_neg, le, ← div_lt_iff₀' (by positivity), ← sub_pos.1 lt]
  obtain ⟨⟨k, lower, upper⟩, -, nonneg : 0 ≤ l - k * y,
    rest_le : l - k * y ≤ y - w.valueGroupStep⟩ :=
    w.exists_sub_mul_mem_Icc (by simp [l]) (by simp [y]) l_lt
  obtain ⟨e, he⟩ := Int.le.dest upper
  have abs_eq : w.abs (t.val⁻¹ ^ N * t ^ e * a) = exp (-(l - k * y)) := by
    rw [← exp_log (w.abs.pos (by simp [ne])), exp_eq_exp]
    simp [l, y, log_mul, ne, show (N : ℝ) = k + e from mod_cast he.symm]
    ring
  have share : l - k * y ≤ μ / N + w.arch := by linarith
  exact ⟨e, by omega, by grw [abs_eq, share], by grw [abs_eq, ← nonneg, neg_zero, exp_zero]⟩

end NumberField
