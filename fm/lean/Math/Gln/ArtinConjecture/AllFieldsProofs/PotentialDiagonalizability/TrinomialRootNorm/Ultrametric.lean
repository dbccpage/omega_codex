import Mathlib.NumberTheory.Padics.Complex
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.UltrametricRootNormEstimate

open Finset

section General

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem norm_natCast_le_of_dvd {p n : ℕ} (h : p ∣ n) : ‖(n : K)‖ ≤ ‖(p : K)‖ := by
  obtain ⟨m, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul]
  calc ‖(p : K)‖ * ‖(m : K)‖ ≤ ‖(p : K)‖ * 1 :=
        mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_natCast_le_one K m) (norm_nonneg _)
    _ = ‖(p : K)‖ := mul_one _

omit [IsUltrametricDist K] in
theorem add_pow_ends (x y : K) (q : ℕ) :
    (x + y) ^ (q + 1) = x ^ (q + 1)
      + (∑ k ∈ range q, x ^ (k + 1) * y ^ (q - k) * ((q + 1).choose (k + 1) : K)) + y ^ (q + 1) := by
  rw [add_pow, sum_range_succ, sum_range_succ']
  simp only [Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, mul_one, Nat.choose_zero_right,
    Nat.sub_zero, one_mul, Nat.add_sub_add_right]
  ring

theorem norm_root_le_one {p q : ℕ} (hp1 : ‖(p : K)‖ < 1) {a z : K} (ha : ‖a‖ ≤ 1)
    (hz : z ^ (q + 1) = (p : K) * z + a) : ‖z‖ ≤ 1 := by
  by_contra h
  push Not at h
  have h1 : ‖z‖ ^ (q + 1) ≤ max (‖(p : K)‖ * ‖z‖) 1 := by
    rw [← norm_pow, hz]
    calc _ ≤ max ‖(p : K) * z‖ ‖a‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ max (‖(p : K)‖ * ‖z‖) 1 := by rw [norm_mul]; exact max_le_max le_rfl ha
  have h2 : ‖z‖ ≤ ‖z‖ ^ (q + 1) := le_self_pow₀ h.le (by omega)
  have h3 : 1 < ‖z‖ ^ (q + 1) := one_lt_pow₀ h (by omega)
  have h4 : ‖(p : K)‖ * ‖z‖ < ‖z‖ := by nlinarith [norm_nonneg (p : K)]
  rcases le_max_iff.mp h1 with h5 | h5 <;> linarith

theorem rootNorm_gen [CharZero K] {p N : ℕ} (hp : p.Prime) (hN : 2 ≤ N) (hp1 : ‖(p : K)‖ < 1)
    {a c w w' : K} (ha : ‖a‖ ≤ 1) (hc : c ^ (p ^ N - 1) = (p : K))
    (hw : w ^ p ^ N = (p : K) * w + a) (hw' : w' ^ p ^ N = (p : K) * w' + a) :
    ‖w‖ ≤ 1 ∧ (w ≠ w' → ‖w - w'‖ = ‖c‖) ∧ ‖((w - w') / c) ^ p ^ N - (w - w') / c‖ < 1 := by
  classical
  have hQPositive : 0 < p ^ N := pow_pos hp.pos N
  have h4 : 4 ≤ p ^ N :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
      _ ≤ p ^ N := Nat.pow_le_pow_right hp.pos hN
  obtain ⟨q, hQ⟩ : ∃ q, p ^ N = q + 1 := ⟨(p ^ N).pred, (Nat.succ_pred_eq_of_pos hQPositive).symm⟩
  rw [hQ, Nat.add_sub_cancel] at hc
  rw [hQ] at hw hw' h4
  rw [hQ]
  have hq0 : q ≠ 0 := by omega
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set P := ‖(p : K)‖ with hPdef
  have hP0 : 0 < P := norm_pos_iff.mpr hp0
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow hq0] at hc
    exact hp0 hc.symm
  set t := ‖c‖ with htdef
  have ht : t ^ q = P := by rw [htdef, ← norm_pow, hc]
  have ht0 : 0 < t := norm_pos_iff.mpr hc0
  have ht1 : t < 1 := by
    by_contra h
    push Not at h
    have := one_le_pow₀ (n := q) h
    linarith
  have hwi := norm_root_le_one hp1 ha hw
  have hw'i := norm_root_le_one hp1 ha hw'
  set d := w - w' with hd
  set δ := ‖d‖ with hδdef
  have hδ0 : 0 ≤ δ := norm_nonneg _
  have hδ1 : δ ≤ 1 := by
    rw [hδdef, hd, sub_eq_add_neg]
    calc ‖w + -w'‖ ≤ max ‖w‖ ‖-w'‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := by rw [norm_neg]; exact max_le hwi hw'i
  set S := ∑ k ∈ range q, d ^ (k + 1) * w' ^ (q - k) * ((q + 1).choose (k + 1) : K) with hS
  have hexp : w ^ (q + 1) = d ^ (q + 1) + S + w' ^ (q + 1) := by
    have := add_pow_ends d w' q
    rwa [hd, sub_add_cancel] at this
  have key : d ^ (q + 1) + S = (p : K) * d := by
    linear_combination hw - hw' - hexp - (p : K) * hd
  set m := max P δ with hmdef
  have hPm : P ≤ m := le_max_left _ _
  have hδm : δ ≤ m := le_max_right _ _
  have hm1 : m ≤ 1 := max_le hp1.le hδ1
  have hterm : ∀ k ∈ range q, ‖d ^ (k + 1) * w' ^ (q - k) * ((q + 1).choose (k + 1) : K)‖ ≤ P * δ * m := by
    intro k hk
    rw [mem_range] at hk
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    have hw'pow : ‖w'‖ ^ (q - k) ≤ 1 := pow_le_one₀ (norm_nonneg _) hw'i
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have hC : ‖((q + 1).choose (0 + 1) : K)‖ ≤ P * P := by
        rw [zero_add, Nat.choose_one_right, ← hQ, Nat.cast_pow, norm_pow]
        calc P ^ N ≤ P ^ 2 := pow_le_pow_of_le_one hP0.le hp1.le hN
          _ = P * P := sq P
      calc δ ^ (0 + 1) * ‖w'‖ ^ (q - 0) * ‖((q + 1).choose (0 + 1) : K)‖
          ≤ δ * 1 * (P * P) := by
            rw [zero_add, pow_one]
            apply mul_le_mul (mul_le_mul_of_nonneg_left hw'pow hδ0) hC (norm_nonneg _) (by positivity)
        _ ≤ P * δ * m := by nlinarith [mul_nonneg hP0.le hδ0]
    · have hdvd : p ∣ (q + 1).choose (k + 1) := by
        rw [← hQ]
        exact hp.dvd_choose_pow (by omega) (by rw [hQ]; omega)
      have hC : ‖((q + 1).choose (k + 1) : K)‖ ≤ P := norm_natCast_le_of_dvd hdvd
      have hδk : δ ^ (k + 1) ≤ δ ^ 2 := pow_le_pow_of_le_one hδ0 hδ1 (by omega)
      calc δ ^ (k + 1) * ‖w'‖ ^ (q - k) * ‖((q + 1).choose (k + 1) : K)‖
          ≤ δ ^ 2 * 1 * P := by
            apply mul_le_mul (mul_le_mul hδk hw'pow (by positivity) (by positivity)) hC (norm_nonneg _)
              (by positivity)
        _ ≤ P * δ * m := by nlinarith [mul_nonneg hP0.le hδ0]
  have hSle : ‖S‖ ≤ P * δ * m :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) hterm
  have hpd : ‖(p : K) * d‖ = P * δ := norm_mul _ _
  have hup : δ ≤ t := by
    rcases eq_or_lt_of_le hδ0 with h0 | hpos
    · rw [← h0]; exact ht0.le
    have h1 : δ ^ (q + 1) ≤ P * δ := by
      have e : d ^ (q + 1) = (p : K) * d + -S := by linear_combination key
      rw [hδdef, ← norm_pow, e]
      calc _ ≤ max ‖(p : K) * d‖ ‖-S‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ P * δ := by
          rw [norm_neg, hpd]
          refine max_le le_rfl (hSle.trans ?_)
          nlinarith [mul_nonneg hP0.le hδ0]
    have h2 : δ ^ q ≤ t ^ q := by
      rw [ht]
      rw [pow_succ] at h1
      exact le_of_mul_le_mul_right (by linarith) hpos
    exact (pow_le_pow_iff_left₀ hδ0 ht0.le hq0).mp h2
  have hm1' : δ < 1 → m < 1 := fun h => max_lt hp1 h
  refine ⟨hwi, ?_, ?_⟩
  · intro hne
    have hdne : d ≠ 0 := sub_ne_zero.mpr hne
    have hpos : 0 < δ := norm_pos_iff.mpr hdne
    refine le_antisymm hup ?_
    by_contra hlt
    push Not at hlt
    have hmlt : m < 1 := hm1' (lt_trans hlt ht1)
    have h1 : δ ^ (q + 1) < P * δ := by
      rw [pow_succ, ← ht]
      exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt hδ0 hq0) hpos
    have h2 : P * δ * m < P * δ := by
      have : 0 < P * δ := mul_pos hP0 hpos
      nlinarith
    have h3 : P * δ ≤ max (δ ^ (q + 1)) (P * δ * m) := by
      have h3' : ‖(p : K) * d‖ ≤ max ‖d ^ (q + 1)‖ ‖S‖ := by
        rw [← key]; exact IsUltrametricDist.norm_add_le_max _ _
      rw [hpd, norm_pow, ← hδdef] at h3'
      exact h3'.trans (max_le_max le_rfl hSle)
    rcases le_max_iff.mp h3 with h4 | h4 <;> linarith
  · by_cases hdz : d = 0
    · rw [hdz]
      simp
    have hpos : 0 < δ := norm_pos_iff.mpr hdz
    have hδt : δ = t := by
      refine le_antisymm hup ?_
      by_contra hlt
      push Not at hlt
      have hmlt : m < 1 := hm1' (lt_trans hlt ht1)
      have h1 : δ ^ (q + 1) < P * δ := by
        rw [pow_succ, ← ht]
        exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt hδ0 hq0) hpos
      have h2 : P * δ * m < P * δ := by
        have : 0 < P * δ := mul_pos hP0 hpos
        nlinarith
      have h3 : P * δ ≤ max (δ ^ (q + 1)) (P * δ * m) := by
        have h3' : ‖(p : K) * d‖ ≤ max ‖d ^ (q + 1)‖ ‖S‖ := by
          rw [← key]; exact IsUltrametricDist.norm_add_le_max _ _
        rw [hpd, norm_pow, ← hδdef] at h3'
        exact h3'.trans (max_le_max le_rfl hSle)
      rcases le_max_iff.mp h3 with h4 | h4 <;> linarith
    have hmlt : m < 1 := hm1' (hδt ▸ ht1)
    have hcq : c ^ (q + 1) = (p : K) * c := by rw [pow_succ, hc]
    have e : ((d / c) ^ (q + 1) - d / c) * c ^ (q + 1) = -S := by
      rw [sub_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hc0), hcq]
      have : d / c * ((p : K) * c) = (p : K) * d := by field_simp
      rw [this]
      linear_combination key
    have hT : 0 < t ^ (q + 1) := pow_pos ht0 _
    have e2 : ‖(d / c) ^ (q + 1) - d / c‖ * t ^ (q + 1) = ‖S‖ := by
      rw [htdef, ← norm_pow, ← norm_mul, e, norm_neg]
    have e3 : ‖S‖ ≤ m * t ^ (q + 1) := by
      calc ‖S‖ ≤ P * δ * m := hSle
        _ = m * t ^ (q + 1) := by rw [hδt, ← ht, pow_succ]; ring
    have : ‖(d / c) ^ (q + 1) - d / c‖ ≤ m := le_of_mul_le_mul_right (e2 ▸ e3) hT
    exact lt_of_le_of_lt this hmlt

end General

theorem norm_p_lt_one (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

end ArtinAllFieldsProofs.UltrametricRootNormEstimate
