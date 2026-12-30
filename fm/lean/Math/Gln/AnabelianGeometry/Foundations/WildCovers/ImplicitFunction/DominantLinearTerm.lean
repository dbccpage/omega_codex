import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.ImplicitFunction.ZeroOnDisc

open Filter Topology

namespace PadicSections
namespace Y

open PadicSections.B

variable {q : ℕ} [Fact q.Prime]

theorem linear_term_dominant_of_unique_zero {ρ : ℝ} (hρ : 0 < ρ) {c : ℕ → ℂ_[q]}
    (hc : Tendsto (fun n => ‖c n‖ * ρ ^ n) atTop (𝓝 0)) (hc1 : c 1 ≠ 0)
    (huniq : ∀ s : ℂ_[q], ‖s‖ ≤ ρ → ∑' k, c k * s ^ k = 0 → s = 0) (hc0 : c 0 = 0) :
    ∀ k, 2 ≤ k → ‖c k‖ * ρ ^ k < ‖c 1‖ * ρ := by
  intro k hk
  by_contra hlt
  push Not at hlt
  set G : ℕ → ℂ_[q] := fun n => c (n + 1) with hG
  have hGt : Tendsto (fun n => ‖G n‖ * ρ ^ n) atTop (𝓝 0) := by
    have := (hc.comp (tendsto_add_atTop_nat 1)).div_const ρ
    rw [zero_div] at this
    refine this.congr fun n => ?_
    simp only [Function.comp, hG, pow_succ]
    field_simp
  have hGN : ‖G 0‖ ≤ ‖G (k - 1)‖ * ρ ^ (k - 1) := by
    simp only [hG, zero_add, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have e : ρ ^ k = ρ ^ (k - 1) * ρ := by rw [← pow_succ]; congr 1; omega
    rw [e, ← mul_assoc] at hlt
    exact le_of_mul_le_mul_right hlt hρ
  obtain ⟨s, hs, hs0⟩ := exists_tsum_eq_zero_on_closedDisc hρ hGt (k - 1) (by omega) hGN
  have hsum := summable_padic_series_of_norm_le hc hs
  have e : ∑' k, c k * s ^ k = s * ∑' n, G n * s ^ n := by
    rw [hsum.tsum_eq_zero_add, hc0, zero_mul, zero_add, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [hG]; ring
  have hs' := huniq s hs (by rw [e, hs0, mul_zero])
  subst hs'
  rw [tsum_eq_single 0 fun n hn => by simp [zero_pow hn]] at hs0
  simp [hG] at hs0
  exact hc1 hs0

theorem exists_gap_below_dominant_linear_term {ρ : ℝ} (hρ : 0 < ρ) {c : ℕ → ℂ_[q]}
    (hc : Tendsto (fun n => ‖c n‖ * ρ ^ n) atTop (𝓝 0)) (hc1 : c 1 ≠ 0)
    (hd : ∀ k, 2 ≤ k → ‖c k‖ * ρ ^ k < ‖c 1‖ * ρ) :
    ∃ δ, δ < ‖c 1‖ * ρ ∧ ∀ k, 2 ≤ k → ‖c k‖ * ρ ^ k ≤ δ := by
  set A := ‖c 1‖ * ρ with hA
  have hA0 : 0 < A := mul_pos (norm_pos_iff.2 hc1) hρ
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hc.eventually (gt_mem_nhds (half_pos hA0)))
  let f : ℕ → ℝ := fun k => ‖c k‖ * ρ ^ k
  rcases (Finset.Ico 2 K).eq_empty_or_nonempty with hT | hT
  · refine ⟨A / 2, by linarith, fun k hk => ?_⟩
    have : ¬ (k < K) := fun h => by
      have : k ∈ Finset.Ico 2 K := Finset.mem_Ico.2 ⟨hk, h⟩
      rw [hT] at this; simp at this
    exact (hK k (by omega)).le
  obtain ⟨k0, hk0, hmax⟩ := (Finset.Ico 2 K).exists_max_image f hT
  refine ⟨max (A / 2) (f k0), max_lt (by linarith) (hd k0 (Finset.mem_Ico.1 hk0).1),
    fun k hk => ?_⟩
  rcases lt_or_ge k K with h | h
  · exact le_max_of_le_right (hmax k (Finset.mem_Ico.2 ⟨hk, h⟩))
  · exact le_max_of_le_left (hK k h).le


theorem eq_of_tsum_eq_of_linear_term_dominant {ρ δ : ℝ} (hρ : 0 < ρ) {c : ℕ → ℂ_[q]}
    (hc : Tendsto (fun n => ‖c n‖ * ρ ^ n) atTop (𝓝 0)) (hδ : δ < ‖c 1‖ * ρ)
    (hd : ∀ k, 2 ≤ k → ‖c k‖ * ρ ^ k ≤ δ) {s s' : ℂ_[q]} (hs : ‖s‖ ≤ ρ) (hs' : ‖s'‖ ≤ ρ)
    (he : ∑' k, c k * s ^ k = ∑' k, c k * s' ^ k) : s = s' := by
  have hδ0 : 0 ≤ δ := (mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le _)).trans (hd 2 le_rfl)
  set w : ℕ → ℂ_[q] := fun k => c k * ∑ i ∈ Finset.range k, s ^ i * s' ^ (k - 1 - i) with hw
  have hgeo : ∀ k, ‖∑ i ∈ Finset.range k, s ^ i * s' ^ (k - 1 - i)‖ ≤ ρ ^ (k - 1) := by
    intro k
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hρ.le _)
      fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [norm_mul, norm_pow, norm_pow]
    calc ‖s‖ ^ i * ‖s'‖ ^ (k - 1 - i) ≤ ρ ^ i * ρ ^ (k - 1 - i) := by gcongr
      _ = ρ ^ (k - 1) := by rw [← pow_add]; congr 1; omega
  have hwle : ∀ k, 1 ≤ k → ‖w k‖ * ρ ≤ ‖c k‖ * ρ ^ k := by
    intro k hk
    rw [hw, norm_mul, mul_assoc]
    have e : ρ ^ k = ρ ^ (k - 1) * ρ := by rw [← pow_succ]; congr 1; omega
    rw [e]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hgeo k) hρ.le) (norm_nonneg _)
  have hws : Summable w := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    rw [Nat.cofinite_eq_atTop]
    have h2 : Tendsto (fun k => ‖c (k + 1)‖ * ρ ^ (k + 1) / ρ) atTop (𝓝 0) := by
      simpa using (hc.comp (tendsto_add_atTop_nat 1)).div_const ρ
    rw [← tendsto_add_atTop_iff_nat 1]
    refine squeeze_zero_norm (fun k => ?_) h2
    rw [le_div_iff₀ hρ]; exact hwle (k + 1) (by omega)
  have hdiff : ∑' k, c k * s ^ k - ∑' k, c k * s' ^ k = (∑' k, w k) * (s - s') := by
    rw [← (summable_padic_series_of_norm_le hc hs).tsum_sub (summable_padic_series_of_norm_le hc hs'), ← tsum_mul_right]
    refine tsum_congr fun k => ?_
    rw [hw, mul_assoc, geom_sum₂_mul, mul_sub]
  have hW : ∑' k, w k = c 1 + ∑' k, w (k + 2) := by
    have h1 : Summable (fun b => w (b + 1)) := (summable_nat_add_iff 1).2 hws
    rw [hws.tsum_eq_zero_add, h1.tsum_eq_zero_add]
    simp [hw]
  have hR : ‖∑' k, w (k + 2)‖ ≤ δ / ρ := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (div_nonneg hδ0 hρ.le)
      fun k => ?_
    rw [le_div_iff₀ hρ]
    exact (hwle (k + 2) (by omega)).trans (hd (k + 2) (by omega))
  have hne : ∑' k, w k ≠ 0 := by
    intro h0
    rw [hW] at h0
    have h1 : ‖c 1‖ ≤ ‖∑' k, w (k + 2)‖ := by
      rw [add_eq_zero_iff_eq_neg.1 h0, norm_neg]
    have h2 : δ / ρ < ‖c 1‖ := by rw [div_lt_iff₀ hρ]; exact hδ
    linarith
  rw [← sub_eq_zero, hdiff] at he
  exact sub_eq_zero.1 ((mul_eq_zero.1 he).resolve_left hne)

theorem deriv_tsum_ne_zero_of_linear_term_dominant {ρ δ : ℝ} (hρ : 0 < ρ) {c : ℕ → ℂ_[q]}
    (hc : Tendsto (fun n => ‖c n‖ * ρ ^ n) atTop (𝓝 0)) (hδ : δ < ‖c 1‖ * ρ)
    (hd : ∀ k, 2 ≤ k → ‖c k‖ * ρ ^ k ≤ δ) {s : ℂ_[q]} (hs : ‖s‖ ≤ ρ) :
    ∑' k, ((k + 1 : ℕ) : ℂ_[q]) * c (k + 1) * s ^ k ≠ 0 := by
  have hδ0 : 0 ≤ δ := (mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le _)).trans (hd 2 le_rfl)
  have hle : ∀ k, ‖((k + 1 : ℕ) : ℂ_[q]) * c (k + 1) * s ^ k‖ * ρ ≤ ‖c (k + 1)‖ * ρ ^ (k + 1) := by
    intro k
    rw [norm_mul, norm_mul, norm_pow, pow_succ]
    have h1 := IsUltrametricDist.norm_natCast_le_one ℂ_[q] (k + 1)
    calc ‖((k + 1 : ℕ) : ℂ_[q])‖ * ‖c (k + 1)‖ * ‖s‖ ^ k * ρ ≤ 1 * ‖c (k + 1)‖ * ρ ^ k * ρ := by
          gcongr
      _ = _ := by ring
  have hsum : Summable (fun k => ((k + 1 : ℕ) : ℂ_[q]) * c (k + 1) * s ^ k) := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    rw [Nat.cofinite_eq_atTop]
    have h2 : Tendsto (fun k => ‖c (k + 1)‖ * ρ ^ (k + 1) / ρ) atTop (𝓝 0) := by
      simpa using (hc.comp (tendsto_add_atTop_nat 1)).div_const ρ
    refine squeeze_zero_norm (fun k => ?_) h2
    rw [le_div_iff₀ hρ]; exact hle k
  rw [hsum.tsum_eq_zero_add]
  simp only [zero_add, pow_zero, mul_one, Nat.cast_one, one_mul]
  intro h0
  have hR : ‖∑' k, ((k + 1 + 1 : ℕ) : ℂ_[q]) * c (k + 1 + 1) * s ^ (k + 1)‖ ≤ δ / ρ := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (div_nonneg hδ0 hρ.le)
      fun k => ?_
    rw [le_div_iff₀ hρ]
    exact (hle (k + 1)).trans (hd (k + 1 + 1) (by omega))
  have h1 : ‖c 1‖ ≤ δ / ρ := by
    rw [add_eq_zero_iff_eq_neg.1 h0, norm_neg] ; exact hR
  have h2 : δ / ρ < ‖c 1‖ := by rw [div_lt_iff₀ hρ]; exact hδ
  linarith

end Y
end PadicSections
