import Mathlib

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.RootsOfUnityNorms
noncomputable section
open Finset
variable (p : ℕ) [hp : Fact p.Prime]

theorem padicValNat_lt_of_lt_pow {e a : ℕ} (ha : a ≠ 0) (hae : a < p ^ e) : padicValNat p a < e := by
  have h1 : p ^ padicValNat p a ∣ a := pow_padicValNat_dvd
  have h2 : p ^ padicValNat p a ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero ha) h1
  have h3 : p ^ padicValNat p a < p ^ e := lt_of_le_of_lt h2 hae
  exact (Nat.pow_lt_pow_iff_right hp.out.one_lt).1 h3

theorem one_div_totient_pow_sub {e v : ℕ} (hv : v < e) :
    (1 : ℝ) / ((p ^ (e - v)).totient : ℝ) = (p : ℝ) ^ v / ((p : ℝ) ^ (e - 1) * ((p : ℝ) - 1)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have h0 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have he : e - v = (e - v - 1) + 1 := by omega
  rw [he, Nat.totient_prime_pow_succ hp.out]
  have hc : (((p ^ (e - v - 1) * (p - 1) : ℕ)) : ℝ) = (p : ℝ) ^ (e - v - 1) * ((p : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.out.one_le, Nat.cast_one]
  rw [hc]
  have hpe : (p : ℝ) ^ (e - 1) = (p : ℝ) ^ (e - v - 1) * (p : ℝ) ^ v := by
    rw [← pow_add]; congr 1; omega
  rw [hpe]
  have : (p : ℝ) ^ (e - v - 1) ≠ 0 := pow_ne_zero _ hp0
  have : (p : ℝ) ^ v ≠ 0 := pow_ne_zero _ hp0
  field_simp

theorem pow_eq_one_add_sum_pow_succ_sub_pow (v : ℕ) :
    (p : ℝ) ^ v = 1 + ∑ i ∈ range v, ((p : ℝ) ^ (i + 1) - (p : ℝ) ^ i) := by
  rw [Finset.sum_range_sub (fun i => (p : ℝ) ^ i) v]; simp

theorem sum_range_padicValNat_eq_sum_ite {a n : ℕ} (ha : a ≠ 0) (hv : padicValNat p a ≤ n) (g : ℕ → ℝ) :
    ∑ i ∈ range (padicValNat p a), g i =
      ∑ i ∈ range n, (if p ^ (i + 1) ∣ a then g i else 0) := by
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext i
  simp only [Finset.mem_range, Finset.mem_filter, padicValNat_dvd_iff_le ha]
  omega

theorem card_filter_pow_dvd_Icc (u j : ℕ) : #{a ∈ Icc 1 u | p ^ j ∣ a} = u / p ^ j := by
  have : Icc 1 u = Ioc 0 u := by ext a; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [this]; exact Nat.Ioc_filter_dvd_card_eq_div u (p ^ j)

theorem rho_sum_le (e u : ℕ) (he : 1 ≤ e) (hu : u < p ^ e) :
    ∑ a ∈ Icc 1 u, (1 : ℝ) / ((p ^ (e - padicValNat p a)).totient : ℝ) ≤
      (u : ℝ) / ((p ^ e).totient : ℝ) + ((e : ℝ) - 1) * u / ((p : ℝ) ^ e) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp0' : (0 : ℝ) < p := by linarith
  set D : ℝ := (p : ℝ) ^ (e - 1) * ((p : ℝ) - 1) with hD
  have hDpos : 0 < D := mul_pos (pow_pos hp0' _) (by linarith)
  have hval : ∀ a ∈ Icc 1 u, padicValNat p a < e := fun a ha => by
    rw [Finset.mem_Icc] at ha
    exact padicValNat_lt_of_lt_pow p (by omega) (by omega)
  have h1 : ∑ a ∈ Icc 1 u, (1 : ℝ) / ((p ^ (e - padicValNat p a)).totient : ℝ) =
      (∑ a ∈ Icc 1 u, (p : ℝ) ^ padicValNat p a) / D := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun a ha => one_div_totient_pow_sub p (hval a ha))
  set g : ℕ → ℝ := fun i => (p : ℝ) ^ (i + 1) - (p : ℝ) ^ i with hg
  have h2 : ∑ a ∈ Icc 1 u, (p : ℝ) ^ padicValNat p a =
      (u : ℝ) + ∑ i ∈ range (e - 1), g i * ((u / p ^ (i + 1) : ℕ) : ℝ) := by
    have : ∀ a ∈ Icc 1 u, (p : ℝ) ^ padicValNat p a =
        1 + ∑ i ∈ range (e - 1), (if p ^ (i + 1) ∣ a then g i else 0) := by
      intro a ha
      have ha0 : a ≠ 0 := by rw [Finset.mem_Icc] at ha; omega
      rw [pow_eq_one_add_sum_pow_succ_sub_pow p, sum_range_padicValNat_eq_sum_ite p (n := e - 1) ha0 (by have := hval a ha; omega) g]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    · simp
    · apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_pow_dvd_Icc p u (i + 1), mul_comm]
  have h3 : ∀ i ∈ range (e - 1), g i * ((u / p ^ (i + 1) : ℕ) : ℝ) ≤ (u : ℝ) * (((p : ℝ) - 1) / p) := by
    intro i _
    have hgi : 0 ≤ g i := by
      simp only [hg, pow_succ]
      have : (0 : ℝ) ≤ (p : ℝ) ^ i := by positivity
      nlinarith
    have hc : ((u / p ^ (i + 1) : ℕ) : ℝ) ≤ (u : ℝ) / ((p : ℝ) ^ (i + 1)) := by
      have := Nat.cast_div_le (α := ℝ) (m := u) (n := p ^ (i + 1))
      simpa [Nat.cast_pow] using this
    calc g i * ((u / p ^ (i + 1) : ℕ) : ℝ) ≤ g i * ((u : ℝ) / ((p : ℝ) ^ (i + 1))) :=
          mul_le_mul_of_nonneg_left hc hgi
      _ = (u : ℝ) * (((p : ℝ) - 1) / p) := by
          simp only [hg]
          have : (p : ℝ) ^ i ≠ 0 := pow_ne_zero _ hp0
          field_simp
          ring
  have h4 : ∑ a ∈ Icc 1 u, (p : ℝ) ^ padicValNat p a ≤
      (u : ℝ) + ((e - 1 : ℕ) : ℝ) * ((u : ℝ) * (((p : ℝ) - 1) / p)) := by
    rw [h2]
    have := Finset.sum_le_sum h3
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    linarith
  have htot : (((p ^ e).totient : ℕ) : ℝ) = D := by
    have he' : e = (e - 1) + 1 := by omega
    rw [hD]; conv_lhs => rw [he']
    rw [Nat.totient_prime_pow_succ hp.out, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.out.one_le,
      Nat.cast_one]
  have hpe : (p : ℝ) ^ e = (p : ℝ) * (p : ℝ) ^ (e - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hcast : ((e - 1 : ℕ) : ℝ) = (e : ℝ) - 1 := by
    rw [Nat.cast_sub he, Nat.cast_one]
  rw [h1, htot]
  calc (∑ a ∈ Icc 1 u, (p : ℝ) ^ padicValNat p a) / D
      ≤ ((u : ℝ) + ((e - 1 : ℕ) : ℝ) * ((u : ℝ) * (((p : ℝ) - 1) / p))) / D :=
        div_le_div_of_nonneg_right h4 hDpos.le
    _ = (u : ℝ) / D + ((e : ℝ) - 1) * u / ((p : ℝ) ^ e) := by
        rw [hcast, hpe, hD]
        have : (p : ℝ) - 1 ≠ 0 := by linarith
        have : (p : ℝ) ^ (e - 1) ≠ 0 := pow_ne_zero _ hp0
        field_simp

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.RootsOfUnityNorms
