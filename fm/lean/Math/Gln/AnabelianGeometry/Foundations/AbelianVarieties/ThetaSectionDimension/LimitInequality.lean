import Mathlib

noncomputable section

open Classical Filter Topology

namespace PadicSections.G.Mv

theorem le_pow_of_coprime_square_bounds (p n h D : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n)
    (H : ∀ m m' : ℕ, 2 ≤ m → ¬ p ∣ m → Nat.Coprime m n → ¬ p ∣ m' → m ^ 2 * n + 2 ≤ m' ^ 2 →
      m ^ (2 * h) * D ≤ m' ^ (2 * h)) : D ≤ n ^ h := by
  by_contra hD
  push Not at hD
  set c : ℝ := Real.sqrt n with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = n := Real.sq_sqrt (by positivity)
  have hc1 : 1 ≤ c := by rw [hc]; exact Real.one_le_sqrt.2 (by exact_mod_cast hn)
  let g : ℝ → ℝ := fun x => (c + 3 * x) ^ (2 * h)
  have hg : Continuous g := by fun_prop
  have hg0 : g 0 = (n : ℝ) ^ h := by
    simp only [g, mul_zero, add_zero]; rw [pow_mul, hc2]
  have hseq : Tendsto (fun j : ℕ => (1 : ℝ) / ((1 + j * p * n : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ => ((1 + j * p * n : ℕ) : ℝ)) atTop atTop := by
      apply tendsto_natCast_atTop_atTop.comp
      apply tendsto_atTop_mono (fun j => ?_) tendsto_id
      simp only [id]
      have : 1 ≤ p * n := Nat.one_le_iff_ne_zero.2 (by positivity)
      nlinarith
    exact (h1.inv_tendsto_atTop).congr (fun j => by simp [one_div])
  have hlim : Tendsto (fun j : ℕ => g ((1 : ℝ) / ((1 + j * p * n : ℕ) : ℝ))) atTop
      (𝓝 ((n : ℝ) ^ h)) := by
    rw [← hg0]; exact (hg.tendsto 0).comp hseq
  have hev := hlim.eventually (gt_mem_nhds (show (n : ℝ) ^ h < (n : ℝ) ^ h + 1 by linarith))
  obtain ⟨j, hj⟩ := (hev.and (eventually_ge_atTop 1)).exists
  obtain ⟨hgj, hj1⟩ := hj
  set m := 1 + j * p * n with hm
  have hm2 : 2 ≤ m := by
    have : 1 ≤ j * p * n := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hcop : Nat.Coprime m (p * n) := by
    rw [hm, show j * p * n = j * (p * n) by ring]
    exact (Nat.coprime_add_mul_right_left 1 (p * n) j).2 (Nat.coprime_one_left _)
  have hpm : ¬ p ∣ m := by
    intro hd
    have := Nat.Coprime.coprime_dvd_right (dvd_mul_right p n) hcop
    have h2 := Nat.Coprime.eq_one_of_dvd this.symm hd
    omega
  have hmn : Nat.Coprime m n := Nat.Coprime.coprime_dvd_right (dvd_mul_left n p) hcop
  set s := Nat.sqrt (m ^ 2 * n + 2) + 1 with hs
  have hs2 : m ^ 2 * n + 2 < s ^ 2 := by
    have := Nat.lt_succ_sqrt (m ^ 2 * n + 2); rw [hs]; nlinarith
  set m' := if p ∣ s then s + 1 else s with hm'
  have hpm' : ¬ p ∣ m' := by
    rw [hm']
    split_ifs with h1
    · intro h2
      have : p ∣ 1 := (Nat.dvd_add_right h1).1 h2
      have := Nat.le_of_dvd one_pos this; omega
    · exact h1
  have hm'2 : m ^ 2 * n + 2 ≤ m' ^ 2 := by
    have : s ≤ m' := by rw [hm']; split_ifs <;> omega
    nlinarith
  have hmain := H m m' hm2 hpm hmn hpm' hm'2
  have hm'le : (m' : ℝ) ≤ m * c + 3 := by
    have h1 : m' ≤ Nat.sqrt (m ^ 2 * n + 2) + 2 := by rw [hm']; split_ifs <;> omega
    have h2 : (Nat.sqrt (m ^ 2 * n + 2) : ℝ) ≤ Real.sqrt ((m ^ 2 * n + 2 : ℕ) : ℝ) :=
      Real.nat_sqrt_le_real_sqrt
    have h3 : Real.sqrt ((m ^ 2 * n + 2 : ℕ) : ℝ) ≤ m * c + 1 := by
      rw [Real.sqrt_le_left (by positivity)]
      push_cast
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      nlinarith
    have : (m' : ℝ) ≤ (Nat.sqrt (m ^ 2 * n + 2) : ℝ) + 2 := by exact_mod_cast h1
    linarith
  have hmpos : (0 : ℝ) < m := by positivity
  have hgj' : ((m' : ℝ)) ^ (2 * h) < (m : ℝ) ^ (2 * h) * ((n : ℝ) ^ h + 1) := by
    have e : (m : ℝ) * c + 3 = m * (c + 3 * (1 / (m : ℝ))) := by field_simp
    have hle : (m' : ℝ) ^ (2 * h) ≤ ((m : ℝ) * c + 3) ^ (2 * h) :=
      pow_le_pow_left₀ (by positivity) hm'le _
    rw [e, mul_pow] at hle
    have : g (1 / (m : ℝ)) < (n : ℝ) ^ h + 1 := by simpa [hm] using hgj
    calc (m' : ℝ) ^ (2 * h) ≤ (m : ℝ) ^ (2 * h) * (c + 3 * (1 / (m : ℝ))) ^ (2 * h) := hle
      _ < (m : ℝ) ^ (2 * h) * ((n : ℝ) ^ h + 1) := by
        apply mul_lt_mul_of_pos_left this (by positivity)
  have hD' : ((n : ℝ) ^ h + 1) ≤ D := by exact_mod_cast hD
  have : (m : ℝ) ^ (2 * h) * ((n : ℝ) ^ h + 1) ≤ (m' : ℝ) ^ (2 * h) := by
    calc (m : ℝ) ^ (2 * h) * ((n : ℝ) ^ h + 1) ≤ (m : ℝ) ^ (2 * h) * D :=
          mul_le_mul_of_nonneg_left hD' (by positivity)
      _ ≤ (m' : ℝ) ^ (2 * h) := by exact_mod_cast hmain
  linarith

end PadicSections.G.Mv
