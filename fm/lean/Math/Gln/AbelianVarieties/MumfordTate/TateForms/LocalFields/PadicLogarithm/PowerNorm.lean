import Mathlib

namespace MumfordTateTateForms

open IsUltrametricDist

section Op

variable {p : ℕ} [Fact p.Prime] {V : Type*} [NormedAddCommGroup V] [IsUltrametricDist V]
  [NormedSpace ℚ_[p] V]

theorem clog_T_norm_le (T : Module.End ℚ_[p] V) {c : ℝ} (hc1 : c ≤ 1)
    (hT : ∀ v, ‖T v - v‖ ≤ c * ‖v‖) (v : V) : ‖T v‖ ≤ ‖v‖ := by
  have h := norm_add_le_max (T v - v) v
  rw [sub_add_cancel] at h
  exact h.trans (max_le ((hT v).trans (mul_le_of_le_one_left (norm_nonneg _) hc1)) le_rfl)

theorem clog_pow_norm_le' (T : Module.End ℚ_[p] V) {c : ℝ} (hc1 : c ≤ 1)
    (hT : ∀ v, ‖T v - v‖ ≤ c * ‖v‖) (k : ℕ) (v : V) : ‖(T ^ k) v‖ ≤ ‖v‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact (clog_T_norm_le T hc1 hT _).trans ih

theorem clog_pow_norm_le (T : Module.End ℚ_[p] V) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hT : ∀ v, ‖T v - v‖ ≤ c * ‖v‖) (k : ℕ) (v : V) : ‖(T ^ k) v - v‖ ≤ c * ‖v‖ := by
  induction k with
  | zero => simp; positivity
  | succ k ih =>
    have hk := clog_pow_norm_le' T hc1 hT k v
    rw [pow_succ', Module.End.mul_apply]
    have e : T ((T ^ k) v) - v = (T ((T ^ k) v) - (T ^ k) v) + ((T ^ k) v - v) := by abel
    rw [e]
    exact (norm_add_le_max _ _).trans (max_le ((hT _).trans (mul_le_mul_of_nonneg_left hk hc0)) ih)

theorem clog_pow_sub_eq_of_lt (T : Module.End ℚ_[p] V) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hT : ∀ v, ‖T v - v‖ ≤ c * ‖v‖) (m : ℕ) (hm : c < ‖(m : ℚ_[p])‖) (w : V) :
    ‖(T ^ m) w - w‖ = ‖(m : ℚ_[p])‖ * ‖T w - w‖ := by
  have h1 : (T ^ m) w - w = (∑ k ∈ Finset.range m, T ^ k) (T w - w) := by
    have h2 := congrArg (fun f : Module.End ℚ_[p] V => f w) (geom_sum_mul T m)
    simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply] at h2
    rw [← h2, map_sub]
  have key : (T ^ m) w - w = (m : ℚ_[p]) • (T w - w)
      + ∑ k ∈ Finset.range m, ((T ^ k) (T w - w) - (T w - w)) := by
    rw [h1, LinearMap.sum_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, Nat.cast_smul_eq_nsmul]
    abel
  set v := T w - w with hv
  by_cases h0 : v = 0
  · rw [key, h0]; simp
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr h0
  have hs : ‖∑ k ∈ Finset.range m, ((T ^ k) v - v)‖ ≤ c * ‖v‖ :=
    norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => clog_pow_norm_le T hc0 hc1 hT k v
  have hlt : ‖∑ k ∈ Finset.range m, ((T ^ k) v - v)‖ < ‖(m : ℚ_[p]) • v‖ := by
    rw [norm_smul]; exact hs.trans_lt (mul_lt_mul_of_pos_right hm hvpos)
  rw [key, norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, norm_smul]

theorem clog_pow_sub_eq (T : Module.End ℚ_[p] V)
    (hT : ∀ v, ‖T v - v‖ ≤ ((p : ℝ) ^ 2)⁻¹ * ‖v‖) (m : ℕ) (w : V) :
    ‖(T ^ m) w - w‖ = ‖(m : ℚ_[p])‖ * ‖T w - w‖ := by
  induction m using Nat.strong_induction_on generalizing T with
  | _ m ih =>
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hc0 : (0 : ℝ) ≤ ((p : ℝ) ^ 2)⁻¹ := by positivity
  have hc1 : ((p : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hcp : ((p : ℝ) ^ 2)⁻¹ < (p : ℝ)⁻¹ := by
    apply inv_strictAnti₀ (by positivity); nlinarith
  by_cases hd : p ∣ m
  · obtain ⟨m', rfl⟩ := hd
    rcases Nat.eq_zero_or_pos m' with h0 | hpos
    · subst h0; simp
    have hlt : m' < p * m' := by
      have := (Fact.out : p.Prime).one_lt; nlinarith
    have hT' : ∀ v, ‖(T ^ p) v - v‖ ≤ ((p : ℝ) ^ 2)⁻¹ * ‖v‖ := clog_pow_norm_le T hc0 hc1 hT p
    have e1 := ih m' hlt (T ^ p) hT'
    have e2 := clog_pow_sub_eq_of_lt T hc0 hc1 hT p (by rw [Padic.norm_p]; exact hcp) w
    rw [pow_mul, e1, e2, Nat.cast_mul, norm_mul]; ring
  · have h1 : ‖(m : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr
      ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hd)
    exact clog_pow_sub_eq_of_lt T hc0 hc1 hT m
      (by rw [h1]; exact lt_of_lt_of_le hcp (inv_le_one_of_one_le₀ hp.le)) w

end Op

end MumfordTateTateForms
