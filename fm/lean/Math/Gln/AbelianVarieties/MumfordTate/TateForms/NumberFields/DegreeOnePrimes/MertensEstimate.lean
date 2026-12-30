import Mathlib

open Filter
noncomputable section
namespace MumfordTateTateForms.LG

theorem exists_abs_sum_sub_mul_le_of_tendsto (a : ℕ → ℝ) (ρ : ℝ)
    (hA : Tendsto (fun x : ℕ => (∑ n ∈ Finset.Icc 1 x, a n) / x) atTop (nhds ρ)) {η : ℝ} (hη : 0 < η) :
    ∃ K, 0 ≤ K ∧ ∀ y : ℕ, |∑ n ∈ Finset.Icc 1 y, a n - ρ * y| ≤ η * y + K := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hA η hη
  have hK : 0 ≤ ∑ y ∈ Finset.range N, |∑ n ∈ Finset.Icc 1 y, a n - ρ * y| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨_, hK, fun y => ?_⟩
  have hy0 : (0:ℝ) ≤ y := Nat.cast_nonneg y
  rcases lt_or_ge y N with h | h
  · have := Finset.single_le_sum (f := fun y : ℕ => |∑ n ∈ Finset.Icc 1 y, a n - ρ * y|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.2 h)
    nlinarith [mul_nonneg hη.le hy0]
  · rcases Nat.eq_zero_or_pos y with h0 | h0
    · subst h0
      simpa using hK
    · have hyp : (0:ℝ) < y := Nat.cast_pos.2 h0
      have h1 := hN y h
      rw [Real.dist_eq] at h1
      have e : ∑ n ∈ Finset.Icc 1 y, a n - ρ * y = ((∑ n ∈ Finset.Icc 1 y, a n) / y - ρ) * y := by
        field_simp
      rw [e, abs_mul, abs_of_pos hyp]
      nlinarith [mul_le_mul_of_nonneg_right h1.le hyp.le]

theorem sum_mul_log_eq_sum_vonMangoldt_mul_sum (a Λ : ℕ → ℝ)
    (conv : ∀ n, n ≠ 0 → a n * Real.log n = ∑ d ∈ n.divisorsAntidiagonal, Λ d.1 * a d.2) (x : ℕ) :
    ∑ n ∈ Finset.Icc 1 x, a n * Real.log n
      = ∑ d ∈ Finset.Icc 1 x, Λ d * ∑ e ∈ Finset.Icc 1 (x / d), a e := by
  have h1 : ∑ n ∈ Finset.Icc 1 x, a n * Real.log n
      = ∑ n ∈ Finset.Icc 1 x, ∑ d ∈ n.divisors, Λ d * a (n / d) := by
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn0 : n ≠ 0 := by
      have := (Finset.mem_Icc.1 hn).1
      omega
    rw [conv n hn0, Nat.sum_divisorsAntidiagonal (fun i j => Λ i * a j)]
  rw [h1, Finset.sum_comm' (t' := Finset.Icc 1 x) (s' := fun d => (Finset.Icc 1 x).filter (d ∣ ·))]
  · refine Finset.sum_congr rfl (fun d hd => ?_)
    rw [Finset.mul_sum]
    have hd1 : 0 < d := (Finset.mem_Icc.1 hd).1
    refine Finset.sum_nbij' (fun n => n / d) (fun e => d * e) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.coe_filter, Finset.coe_Icc, Set.mem_Icc, Set.mem_setOf_eq] at hn ⊢
      obtain ⟨⟨h1, h2⟩, hdn⟩ := hn
      refine ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd1, Nat.div_le_div_right h2⟩
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.coe_filter, Finset.coe_Icc, Set.mem_Icc, Set.mem_setOf_eq] at he ⊢
      have : d * (x / d) ≤ x := Nat.mul_div_le x d
      have : d * e ≤ d * (x / d) := Nat.mul_le_mul_left d he.2
      refine ⟨⟨Nat.mul_pos hd1 he.1, by omega⟩, dvd_mul_right d e⟩
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.coe_filter, Finset.coe_Icc, Set.mem_Icc, Set.mem_setOf_eq] at hn
      exact Nat.mul_div_cancel' hn.2
    · intro e _
      exact Nat.mul_div_cancel_left e hd1
    · intro n _
      rfl
  · intro n d
    simp only [Finset.mem_Icc, Nat.mem_divisors, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, hdn, -⟩
      have := Nat.le_of_dvd (by omega) hdn
      have := Nat.pos_of_dvd_of_pos hdn (by omega)
      exact ⟨⟨⟨h1, h2⟩, hdn⟩, by omega, by omega⟩
    · rintro ⟨⟨⟨h1, h2⟩, hdn⟩, -⟩
      exact ⟨⟨h1, h2⟩, hdn, by omega⟩

theorem abs_sum_mul_log_sub_mertens_sum_le (a Λ : ℕ → ℝ) (ρ C : ℝ) (hρ : 0 ≤ ρ) (hΛ : ∀ n, 0 ≤ Λ n)
    (conv : ∀ n, n ≠ 0 → a n * Real.log n = ∑ d ∈ n.divisorsAntidiagonal, Λ d.1 * a d.2)
    (hA : Tendsto (fun x : ℕ => (∑ n ∈ Finset.Icc 1 x, a n) / x) atTop (nhds ρ))
    (hψ : ∀ x : ℕ, ∑ n ∈ Finset.Icc 1 x, Λ n ≤ C * x) {η : ℝ} (hη : 0 < η) :
    ∃ K, ∀ x : ℕ, |∑ n ∈ Finset.Icc 1 x, a n * Real.log n - ρ * x * ∑ n ∈ Finset.Icc 1 x, Λ n / n|
      ≤ η * x * ∑ n ∈ Finset.Icc 1 x, Λ n / n + K * x := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_sum_sub_mul_le_of_tendsto a ρ hA hη
  refine ⟨(K + ρ) * C, fun x => ?_⟩
  have e1 : ∑ n ∈ Finset.Icc 1 x, a n * Real.log n - ρ * x * ∑ n ∈ Finset.Icc 1 x, Λ n / n
      = ∑ d ∈ Finset.Icc 1 x, Λ d * (∑ e ∈ Finset.Icc 1 (x / d), a e - ρ * ((x:ℝ) / d)) := by
    rw [sum_mul_log_eq_sum_vonMangoldt_mul_sum a Λ conv x, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    ring
  have e2 : η * x * ∑ n ∈ Finset.Icc 1 x, Λ n / n + (K + ρ) * ∑ n ∈ Finset.Icc 1 x, Λ n
      = ∑ d ∈ Finset.Icc 1 x, Λ d * (η * ((x:ℝ) / d) + (K + ρ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    ring
  have hψx := hψ x
  have hKρ : 0 ≤ K + ρ := by linarith
  have step : |∑ d ∈ Finset.Icc 1 x, Λ d * (∑ e ∈ Finset.Icc 1 (x / d), a e - ρ * ((x:ℝ) / d))|
      ≤ ∑ d ∈ Finset.Icc 1 x, Λ d * (η * ((x:ℝ) / d) + (K + ρ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun d hd => ?_))
    rw [abs_mul, abs_of_nonneg (hΛ d)]
    refine mul_le_mul_of_nonneg_left ?_ (hΛ d)
    have hd : 0 < d := (Finset.mem_Icc.1 hd).1
    have hdR : (0:ℝ) < d := Nat.cast_pos.2 hd
    have f1 : ((x / d : ℕ) : ℝ) ≤ (x:ℝ) / d := Nat.cast_div_le
    have f2 : (x:ℝ) / d < ((x / d : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hdR]
      have h5 : x < d * (x / d + 1) := Nat.lt_mul_div_succ x hd
      have h6 : (x:ℝ) < d * (((x / d : ℕ) : ℝ) + 1) := by exact_mod_cast h5
      linarith
    have h3 := abs_le.1 (hK (x / d))
    have h7 : 0 ≤ ρ * ((x:ℝ) / d - ((x / d : ℕ) : ℝ)) := mul_nonneg hρ (by linarith)
    have h8 : ρ * ((x:ℝ) / d - ((x / d : ℕ) : ℝ)) ≤ ρ := by nlinarith
    have h9 : η * ((x / d : ℕ) : ℝ) ≤ η * ((x:ℝ) / d) := mul_le_mul_of_nonneg_left f1 hη.le
    rw [abs_le]
    constructor <;> nlinarith
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left hψx hKρ]

theorem sum_mul_log_lower_bound_div (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (x M : ℕ) (hM : 0 < M) :
    (∑ n ∈ Finset.Icc 1 x, a n) * Real.log x - (∑ n ∈ Finset.Icc 1 x, a n) * Real.log M
      - (∑ n ∈ Finset.Icc 1 (x / M), a n) * Real.log x ≤ ∑ n ∈ Finset.Icc 1 x, a n * Real.log n := by
  have hsub : ∑ n ∈ Finset.Icc 1 (x / M), a n
      = ∑ n ∈ Finset.Icc 1 x, if n ≤ x / M then a n else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext n
    simp only [Finset.mem_Icc, Finset.mem_filter]
    have := Nat.div_le_self x M
    omega
  rw [hsub]
  simp only [Finset.sum_mul]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum (fun n hn => ?_)
  obtain ⟨hn1, hnx⟩ := Finset.mem_Icc.1 hn
  have hn0 : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn0
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have han := ha n
  split_ifs with h
  · nlinarith [mul_nonneg han hlogM, mul_nonneg han hlogn]
  · have hlt : x < n * M := (Nat.div_lt_iff_lt_mul hM).1 (by omega)
    have hx0 : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    have hlog : Real.log x ≤ Real.log n + Real.log M := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log hx0 (by exact_mod_cast hlt.le)
    nlinarith [mul_le_mul_of_nonneg_left hlog han]

theorem tendsto_sum_mul_log_div_mul_log (a : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (ha : ∀ n, 0 ≤ a n)
    (hA : Tendsto (fun x : ℕ => (∑ n ∈ Finset.Icc 1 x, a n) / x) atTop (nhds ρ)) :
    Tendsto (fun x : ℕ => (∑ n ∈ Finset.Icc 1 x, a n * Real.log n) / (x * Real.log x))
      atTop (nhds ρ) := by
  have hlog : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨K, hK0, hK⟩ := exists_abs_sum_sub_mul_le_of_tendsto a ρ hA one_pos
    obtain ⟨M, hM⟩ := exists_nat_gt ((ρ + 1) / (ρ - b))
    have hMpos : (0:ℝ) < M := lt_trans (div_pos (by linarith) (by linarith)) hM
    have hM1 : 0 < M := by exact_mod_cast hMpos
    have hlim : Tendsto (fun x : ℕ => (∑ n ∈ Finset.Icc 1 x, a n) / x * (1 - Real.log M / Real.log x)
        - ((ρ + 1) / M + K / x)) atTop (nhds (ρ * (1 - 0) - ((ρ + 1) / M + 0))) :=
      (hA.mul (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog))).sub
        (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
    have hbl : b < ρ * (1 - 0) - ((ρ + 1) / M + 0) := by
      have h1 : (ρ + 1) / (M:ℝ) < ρ - b := by
        rw [div_lt_iff₀ hMpos]
        rw [div_lt_iff₀ (by linarith)] at hM
        linarith
      linarith
    filter_upwards [hlim.eventually (lt_mem_nhds hbl), eventually_ge_atTop 2] with x h1 hx
    refine lt_of_lt_of_le h1 ?_
    have hxR : (2:ℝ) ≤ x := by exact_mod_cast hx
    have hx0 : (0:ℝ) < x := by linarith
    have hl0 : 0 < Real.log x := Real.log_pos (by linarith)
    rw [le_div_iff₀ (mul_pos hx0 hl0)]
    have e : ((∑ n ∈ Finset.Icc 1 x, a n) / x * (1 - Real.log M / Real.log x)
        - ((ρ + 1) / M + K / x)) * (x * Real.log x)
        = (∑ n ∈ Finset.Icc 1 x, a n) * Real.log x - (∑ n ∈ Finset.Icc 1 x, a n) * Real.log M
          - ((ρ + 1) * x / M + K) * Real.log x := by
      field_simp
    rw [e]
    have hlow := sum_mul_log_lower_bound_div a ha x M hM1
    have hxM := (abs_le.1 (hK (x / M))).2
    have f1 : ((x / M : ℕ) : ℝ) ≤ (x:ℝ) / M := Nat.cast_div_le
    have f2 : (ρ + 1) * ((x / M : ℕ) : ℝ) ≤ (ρ + 1) * x / M := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left f1 (by linarith)
    have f3 : ∑ n ∈ Finset.Icc 1 (x / M), a n ≤ (ρ + 1) * x / M + K := by linarith
    nlinarith [mul_le_mul_of_nonneg_right f3 hl0.le]
  · intro b hb
    filter_upwards [hA.eventually (gt_mem_nhds hb), eventually_ge_atTop 2] with x h1 hx
    refine lt_of_le_of_lt ?_ h1
    have hxR : (2:ℝ) ≤ x := by exact_mod_cast hx
    have hx0 : (0:ℝ) < x := by linarith
    have hl0 : 0 < Real.log x := Real.log_pos (by linarith)
    have hup : ∑ n ∈ Finset.Icc 1 x, a n * Real.log n ≤ (∑ n ∈ Finset.Icc 1 x, a n) * Real.log x := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun n hn => ?_)
      obtain ⟨hn1, hnx⟩ := Finset.mem_Icc.1 hn
      have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hn0 (by exact_mod_cast hnx)) (ha n)
    rw [div_le_iff₀ (mul_pos hx0 hl0)]
    have e : (∑ n ∈ Finset.Icc 1 x, a n) / x * (x * Real.log x)
        = (∑ n ∈ Finset.Icc 1 x, a n) * Real.log x := by
      field_simp
    rw [e]
    exact hup

theorem mertensOf (a Λ : ℕ → ℝ) (ρ C : ℝ) (hρ : 0 < ρ) (ha : ∀ n, 0 ≤ a n) (hΛ : ∀ n, 0 ≤ Λ n)
    (conv : ∀ n, n ≠ 0 → a n * Real.log n = ∑ d ∈ n.divisorsAntidiagonal, Λ d.1 * a d.2)
    (hA : Tendsto (fun x : ℕ => (∑ n ∈ Finset.Icc 1 x, a n) / x) atTop (nhds ρ)) (hψ : ∀ x : ℕ, ∑ n ∈ Finset.Icc 1 x, Λ n ≤ C * x) :
    Tendsto (fun x : ℕ => (∑ n ∈ Finset.Icc 1 x, Λ n / n) / Real.log x) atTop (nhds 1) := by
  have hlog : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hg := tendsto_sum_mul_log_div_mul_log a ρ hρ ha hA
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨η, hηd⟩ : ∃ η : ℝ, η = ρ * (1 - b) / 2 := ⟨_, rfl⟩
    have hη : 0 < η := by
      rw [hηd]
      exact div_pos (mul_pos hρ (by linarith)) two_pos
    obtain ⟨K, hK⟩ := abs_sum_mul_log_sub_mertens_sum_le a Λ ρ C hρ.le hΛ conv hA hψ hη
    have hlim : Tendsto (fun x : ℕ => ((∑ n ∈ Finset.Icc 1 x, a n * Real.log n) / (x * Real.log x)
        - K / Real.log x) / (ρ + η)) atTop (nhds ((ρ - 0) / (ρ + η))) :=
      (hg.sub (tendsto_const_nhds.div_atTop hlog)).div_const _
    have hbl : b < (ρ - 0) / (ρ + η) := by
      rw [sub_zero, lt_div_iff₀ (by linarith), hηd]
      nlinarith [mul_pos (mul_pos hρ (show (0:ℝ) < 1 - b by linarith)) (show (0:ℝ) < 2 - b by linarith)]
    filter_upwards [hlim.eventually (lt_mem_nhds hbl), eventually_ge_atTop 2] with x h1 hx
    refine lt_of_lt_of_le h1 ?_
    have hxR : (2:ℝ) ≤ x := by exact_mod_cast hx
    have hx0 : (0:ℝ) < x := by linarith
    have hl0 : 0 < Real.log x := Real.log_pos (by linarith)
    have hρη : 0 < ρ + η := by linarith
    have hk := (abs_le.1 (hK x)).2
    have e : ((∑ n ∈ Finset.Icc 1 x, Λ n / n) / Real.log x)
        - ((∑ n ∈ Finset.Icc 1 x, a n * Real.log n) / (x * Real.log x) - K / Real.log x) / (ρ + η)
        = ((ρ + η) * x * (∑ n ∈ Finset.Icc 1 x, Λ n / n) + K * x
          - ∑ n ∈ Finset.Icc 1 x, a n * Real.log n) / (x * Real.log x * (ρ + η)) := by
      field_simp
      ring
    have hnn : 0 ≤ ((ρ + η) * x * (∑ n ∈ Finset.Icc 1 x, Λ n / n) + K * x
          - ∑ n ∈ Finset.Icc 1 x, a n * Real.log n) / (x * Real.log x * (ρ + η)) :=
      div_nonneg (by nlinarith) (by positivity)
    linarith
  · intro b hb
    obtain ⟨η, hηd⟩ : ∃ η : ℝ, η = ρ * (b - 1) / (2 * b) := ⟨_, rfl⟩
    have hb0 : 0 < b := by linarith
    have hη : 0 < η := by
      rw [hηd]
      exact div_pos (mul_pos hρ (by linarith)) (by linarith)
    have hbe : b * (ρ - η) = ρ * (b + 1) / 2 := by
      rw [hηd]
      field_simp
      ring
    have hρη : 0 < ρ - η := by
      have : 0 < b * (ρ - η) := by
        rw [hbe]
        exact div_pos (mul_pos hρ (by linarith)) two_pos
      nlinarith
    obtain ⟨K, hK⟩ := abs_sum_mul_log_sub_mertens_sum_le a Λ ρ C hρ.le hΛ conv hA hψ hη
    have hlim : Tendsto (fun x : ℕ => ((∑ n ∈ Finset.Icc 1 x, a n * Real.log n) / (x * Real.log x)
        + K / Real.log x) / (ρ - η)) atTop (nhds ((ρ + 0) / (ρ - η))) :=
      (hg.add (tendsto_const_nhds.div_atTop hlog)).div_const _
    have hbu : (ρ + 0) / (ρ - η) < b := by
      rw [add_zero, div_lt_iff₀ hρη]
      nlinarith [hbe, mul_pos hρ (sub_pos.2 hb)]
    filter_upwards [hlim.eventually (gt_mem_nhds hbu), eventually_ge_atTop 2] with x h1 hx
    refine lt_of_le_of_lt ?_ h1
    have hxR : (2:ℝ) ≤ x := by exact_mod_cast hx
    have hx0 : (0:ℝ) < x := by linarith
    have hl0 : 0 < Real.log x := Real.log_pos (by linarith)
    have hk := (abs_le.1 (hK x)).1
    have e : ((∑ n ∈ Finset.Icc 1 x, a n * Real.log n) / (x * Real.log x) + K / Real.log x) / (ρ - η)
        - ((∑ n ∈ Finset.Icc 1 x, Λ n / n) / Real.log x)
        = (∑ n ∈ Finset.Icc 1 x, a n * Real.log n + K * x
          - (ρ - η) * x * (∑ n ∈ Finset.Icc 1 x, Λ n / n)) / (x * Real.log x * (ρ - η)) := by
      field_simp
    have hnn : 0 ≤ (∑ n ∈ Finset.Icc 1 x, a n * Real.log n + K * x
          - (ρ - η) * x * (∑ n ∈ Finset.Icc 1 x, Λ n / n)) / (x * Real.log x * (ρ - η)) :=
      div_nonneg (by nlinarith) (by positivity)
    linarith

end MumfordTateTateForms.LG
