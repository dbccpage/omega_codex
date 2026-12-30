import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.PadicAnalysis.StrassmannWronskianStatements

open Filter Topology

namespace PadicSections
namespace B
namespace StrassmannTheorem

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

theorem summable_mul_pow {a : ℕ → K} (ha : Tendsto (fun n => ‖a n‖) atTop (𝓝 0)) {z : K}
    (hz : ‖z‖ ≤ 1) : Summable fun n => a n * z ^ n := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) ha
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem norm_term_le (a : ℕ → K) {z : K} (hz : ‖z‖ ≤ 1) (n : ℕ) : ‖a n * z ^ n‖ ≤ ‖a n‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

noncomputable def tail (a : ℕ → K) (α : K) (m : ℕ) : K := ∑' k, a (k + (m + 1)) * α ^ k

omit [CompleteSpace K] in
theorem tail_norm_le {a : ℕ → K} {α : K} (hα : ‖α‖ ≤ 1) {r : ℝ} (hr : 0 ≤ r) {m : ℕ}
    (h : ∀ k, m < k → ‖a k‖ ≤ r) : ‖tail a α m‖ ≤ r := by
  apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hr
  intro k
  exact (norm_term_le (fun k => a (k + (m + 1))) hα k).trans (h _ (by omega))

omit [CompleteSpace K] in
theorem tail_tendsto {a : ℕ → K} (ha : Tendsto (fun n => ‖a n‖) atTop (𝓝 0)) {α : K}
    (hα : ‖α‖ ≤ 1) : Tendsto (fun m => ‖tail a α m‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at ha ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := ha (ε / 2) (by positivity)
  refine ⟨M, fun m hm => ?_⟩
  have h1 : ‖tail a α m‖ ≤ ε / 2 := by
    refine tail_norm_le hα (by positivity) (fun k hk => ?_)
    have := hM k (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
    exact this.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  linarith

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem shift_tendsto {a : ℕ → K} (ha : Tendsto (fun n => ‖a n‖) atTop (𝓝 0)) (m : ℕ) :
    Tendsto (fun k => ‖a (k + m)‖) atTop (𝓝 0) :=
  (tendsto_add_atTop_iff_nat (f := fun n => ‖a n‖) m).2 ha

theorem tail_succ {a : ℕ → K} (ha : Tendsto (fun n => ‖a n‖) atTop (𝓝 0)) {α : K}
    (hα : ‖α‖ ≤ 1) (m : ℕ) : tail a α m = a (m + 1) + α * tail a α (m + 1) := by
  unfold tail
  have hs : Summable fun k => a (k + (m + 1)) * α ^ k :=
    summable_mul_pow (shift_tendsto ha (m + 1)) hα
  rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
  congr 1
  · simp
  · apply tsum_congr
    intro k
    rw [show k + 1 + (m + 1) = k + (m + 1 + 1) by omega, pow_succ]
    ring

theorem tail_zero {a : ℕ → K} (ha : Tendsto (fun n => ‖a n‖) atTop (𝓝 0)) {α : K}
    (hα : ‖α‖ ≤ 1) (h0 : HasSum (fun n => a n * α ^ n) 0) : a 0 = -(α * tail a α 0) := by
  have e := h0.tsum_eq
  rw [(summable_mul_pow ha hα).tsum_eq_zero_add] at e
  unfold tail
  rw [← tsum_mul_left]
  have : ∑' n, a (n + 1) * α ^ (n + 1) = ∑' k, α * (a (k + (0 + 1)) * α ^ k) := by
    apply tsum_congr; intro k; rw [pow_succ]; ring
  rw [← this]
  simp only [pow_zero, mul_one] at e
  linear_combination e

theorem tail_zeros {a : ℕ → K} (ha : Tendsto (fun n => ‖a n‖) atTop (𝓝 0)) {α : K}
    (hα : ‖α‖ ≤ 1) (h0 : HasSum (fun n => a n * α ^ n) 0) {z : K} (hz : ‖z‖ ≤ 1)
    (hz0 : HasSum (fun n => a n * z ^ n) 0) (hza : z ≠ α) :
    HasSum (fun n => tail a α n * z ^ n) 0 := by
  have hG := summable_mul_pow (tail_tendsto ha hα) hz
  have hG1 : Summable fun n => tail a α (n + 1) * z ^ (n + 1) :=
    (summable_nat_add_iff (f := fun n => tail a α n * z ^ n) 1).2 hG
  have e1 := hz0.tsum_eq
  rw [(summable_mul_pow ha hz).tsum_eq_zero_add] at e1
  have e2 : ∀ n, a (n + 1) * z ^ (n + 1) =
      z * (tail a α n * z ^ n) - α * (tail a α (n + 1) * z ^ (n + 1)) := by
    intro n; rw [tail_succ ha hα n, pow_succ]; ring
  rw [tsum_congr e2, (hG.mul_left z).tsum_sub (hG1.mul_left α), tsum_mul_left, tsum_mul_left,
    tail_zero ha hα h0] at e1
  have e3 := hG.tsum_eq_zero_add
  have key : (z - α) * ∑' n, tail a α n * z ^ n = 0 := by
    simp only [pow_zero, mul_one] at e1 e3
    linear_combination e1 - α * e3
  rcases mul_eq_zero.1 key with h | h
  · exact absurd (sub_eq_zero.1 h) hza
  · exact hG.hasSum_iff.2 h

theorem finite_zeros (N : ℕ) : ∀ (a : ℕ → K), Tendsto (fun n => ‖a n‖) atTop (𝓝 0) →
    (∀ n, ‖a n‖ ≤ ‖a N‖) → (∃ r < ‖a N‖, ∀ n, N < n → ‖a n‖ ≤ r) →
    {z : K | ‖z‖ ≤ 1 ∧ HasSum (fun n => a n * z ^ n) 0}.Finite := by
  induction N with
  | zero =>
    rintro a ha - ⟨r, hr, hrb⟩
    refine Set.finite_empty.subset ?_
    rintro z ⟨hz, hz0⟩
    have e := hz0.tsum_eq
    rw [(summable_mul_pow ha hz).tsum_eq_zero_add] at e
    have hr0 : 0 ≤ r := (norm_nonneg _).trans (hrb 1 (by omega))
    have h1 : ‖∑' n, a (n + 1) * z ^ (n + 1)‖ ≤ r :=
      IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hr0
        (fun n => (norm_term_le a hz (n + 1)).trans (hrb _ (by omega)))
    have h2 : a 0 = -∑' n, a (n + 1) * z ^ (n + 1) := by
      simp only [pow_zero, mul_one] at e; linear_combination e
    rw [h2, norm_neg] at hr
    exact absurd (h1.trans_lt hr) (lt_irrefl _)
  | succ N ih =>
    rintro a ha hmax ⟨r, hr, hrb⟩
    rcases Set.eq_empty_or_nonempty {z : K | ‖z‖ ≤ 1 ∧ HasSum (fun n => a n * z ^ n) 0} with
      he | ⟨α, hα, hα0⟩
    · rw [he]; exact Set.finite_empty
    have hr0 : 0 ≤ r := (norm_nonneg _).trans (hrb (N + 2) (by omega))
    have hbN : ‖tail a α N‖ = ‖a (N + 1)‖ := by
      rw [tail_succ ha hα N]
      have h1 : ‖α * tail a α (N + 1)‖ < ‖a (N + 1)‖ := by
        rw [norm_mul]
        calc ‖α‖ * ‖tail a α (N + 1)‖ ≤ ‖tail a α (N + 1)‖ :=
              mul_le_of_le_one_left (norm_nonneg _) hα
          _ ≤ r := tail_norm_le hα hr0 (fun n hn => hrb n (by omega))
          _ < _ := hr
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne', max_eq_left h1.le]
    have hfin := ih (tail a α) (tail_tendsto ha hα)
      (fun n => hbN ▸ tail_norm_le hα (norm_nonneg _) (fun k _ => hmax k))
      ⟨r, hbN ▸ hr, fun n hn => tail_norm_le hα hr0 (fun k hk => hrb k (by omega))⟩
    refine (hfin.insert α).subset ?_
    rintro z ⟨hz, hz0⟩
    by_cases hza : z = α
    · exact Or.inl hza
    · exact Or.inr ⟨hz, tail_zeros ha hα hα0 hz hz0 hza⟩

omit [NormedField K] [IsUltrametricDist K] [CompleteSpace K] in
theorem exists_lt_bound (x : ℕ → ℝ) (C : ℝ) (hx : ∀ n, x n < C) (M : ℕ) :
    ∀ r0 < C, (∀ n, M ≤ n → x n ≤ r0) → ∃ r < C, ∀ n, x n ≤ r := by
  induction M with
  | zero => intro r0 h0 h; exact ⟨r0, h0, fun n => h n (Nat.zero_le _)⟩
  | succ M ih =>
    intro r0 h0 h
    refine ih (max r0 (x M)) (max_lt h0 (hx M)) (fun n hn => ?_)
    rcases eq_or_lt_of_le hn with rfl | hlt
    · exact le_max_right _ _
    · exact (h n hlt).trans (le_max_left _ _)

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem exists_index (a : ℕ → K) (ha : Tendsto (fun n => ‖a n‖) atTop (𝓝 0))
    (hne : ∃ n, a n ≠ 0) :
    ∃ N, (∀ n, ‖a n‖ ≤ ‖a N‖) ∧ ∃ r < ‖a N‖, ∀ n, N < n → ‖a n‖ ≤ r := by
  obtain ⟨n0, hn0⟩ := hne
  have hC0 : 0 < ‖a n0‖ := norm_pos_iff.2 hn0
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 ha (‖a n0‖ / 2) (by positivity)
  have hM' : ∀ n, M ≤ n → ‖a n‖ < ‖a n0‖ / 2 := fun n hn => by
    have := hM n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
  have hn0M : n0 < M := by
    by_contra h
    have := hM' n0 (by omega)
    linarith
  obtain ⟨m, hm, hmax⟩ :=
    (Finset.range M).exists_max_image (fun n => ‖a n‖) ⟨n0, Finset.mem_range.2 hn0M⟩
  have hge : ‖a n0‖ ≤ ‖a m‖ := hmax n0 (Finset.mem_range.2 hn0M)
  have hT : ((Finset.range M).filter (fun n => ‖a n‖ = ‖a m‖)).Nonempty :=
    ⟨m, Finset.mem_filter.2 ⟨hm, rfl⟩⟩
  obtain ⟨N, hNdef⟩ : ∃ N, N = ((Finset.range M).filter (fun n => ‖a n‖ = ‖a m‖)).max' hT :=
    ⟨_, rfl⟩
  have hNT := hNdef ▸ ((Finset.range M).filter (fun n => ‖a n‖ = ‖a m‖)).max'_mem hT
  rw [Finset.mem_filter] at hNT
  have hall : ∀ n, ‖a n‖ ≤ ‖a N‖ := by
    intro n
    rw [hNT.2]
    by_cases hn : n < M
    · exact hmax n (Finset.mem_range.2 hn)
    · have := hM' n (by omega); linarith
  have hstrict : ∀ n, N < n → ‖a n‖ < ‖a N‖ := by
    intro n hn
    rw [hNT.2]
    by_cases hnM : n < M
    · refine lt_of_le_of_ne (hmax n (Finset.mem_range.2 hnM)) (fun heq => ?_)
      have hmem : n ∈ (Finset.range M).filter (fun n => ‖a n‖ = ‖a m‖) :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 hnM, heq⟩
      have := Finset.le_max' _ n hmem
      rw [← hNdef] at this
      omega
    · have := hM' n (by omega); linarith
  refine ⟨N, hall, ?_⟩
  obtain ⟨r, hr, hrb⟩ := exists_lt_bound (fun k => ‖a (k + (N + 1))‖) ‖a N‖
    (fun k => hstrict _ (by omega)) M (‖a N‖ / 2) (by rw [hNT.2]; linarith)
    (fun k hk => by
      have := hM' (k + (N + 1)) (by omega)
      rw [hNT.2]; linarith)
  refine ⟨r, hr, fun n hn => ?_⟩
  have := hrb (n - (N + 1))
  rwa [Nat.sub_add_cancel (by omega)] at this

theorem strassmann_finite_zeros (a : ℕ → K) (ha : Tendsto (fun n => ‖a n‖) atTop (𝓝 0)) (hne : ∃ n, a n ≠ 0) :
    {z : K | ‖z‖ ≤ 1 ∧ HasSum (fun n => a n * z ^ n) 0}.Finite := by
  obtain ⟨N, hall, hr⟩ := exists_index a ha hne
  exact finite_zeros N a ha hall hr

end StrassmannTheorem

theorem strassmannFiniteZeros_holds : StrassmannFiniteZeros := by
  intro q _ a ha hne
  exact StrassmannTheorem.strassmann_finite_zeros a ha hne

theorem padicSeriesEqOfNatValues_holds : PadicSeriesEqOfNatValues := by
  intro q _ a b ha hb h
  by_contra hab
  have hne : ∃ n, (a - b) n ≠ 0 := by
    by_contra h'
    push Not at h'
    exact hab (funext fun n => sub_eq_zero.1 (h' n))
  have hc : Tendsto (fun n => ‖(a - b) n‖) atTop (𝓝 0) := by
    have := ha.add hb
    rw [zero_add] at this
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => norm_sub_le _ _) this
  have hfin := StrassmannTheorem.strassmann_finite_zeros (a - b) hc hne
  refine (Set.infinite_of_injective_forall_mem (f := fun s : ℕ => (s : ℂ_[q]))
    Nat.cast_injective (fun s => ?_)) hfin
  have hs : ‖(s : ℂ_[q])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one ℂ_[q] s
  refine ⟨hs, ?_⟩
  have h1 := (StrassmannTheorem.summable_mul_pow ha hs).hasSum.sub (StrassmannTheorem.summable_mul_pow hb hs).hasSum
  rw [h s, sub_self] at h1
  simpa [Pi.sub_apply, sub_mul] using h1

end B
end PadicSections
