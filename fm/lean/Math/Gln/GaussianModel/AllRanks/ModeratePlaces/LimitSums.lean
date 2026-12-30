import Mathlib

namespace Grand.Place

open Filter Topology Finset Asymptotics

variable {A : Type*} [CommRing A] [Algebra ℝ A] (Y : A →ₗ[ℝ] ℝ) (h p : A) (d : ℕ)

theorem tendsto_increment :
    Tendsto (fun s : ℕ => (Y ((s • h + p) ^ (d + 1)) - Y ((s • h) ^ (d + 1))) / s ^ d) atTop (𝓝 ((d + 1) * Y (p * h ^ d))) := by
  have e (s j : ℕ) : Y ((s • h) ^ j * p ^ (d + 1 - j) * (d + 1).choose j) = s ^ j * ((d + 1).choose j * Y (p ^ (d + 1 - j) * h ^ j)) := by
    rw [show (s • h) ^ j * p ^ (d + 1 - j) * (d + 1).choose j = s ^ j • (d + 1).choose j • (p ^ (d + 1 - j) * h ^ j) by simp; ring, map_nsmul, map_nsmul]
    simp
  have t := (tendsto_finsetSum (range d) fun j m => ((tendsto_pow_div_pow_atTop_zero (mem_range.1 m)).comp tendsto_natCast_atTop_atTop).mul_const
    ((d + 1).choose j * Y (p ^ (d + 1 - j) * h ^ j))).add_const ((d + 1) * Y (p * h ^ d))
  simp only [zero_mul, sum_const_zero, zero_add] at t
  refine t.congr' ((eventually_ne_atTop 0).mono fun s o => ?_)
  dsimp only
  rw [add_pow, sum_range_succ, map_add, map_sum, sum_range_succ]
  rw [Nat.sub_self, Nat.choose_self, pow_zero, Nat.cast_one, mul_one, mul_one, add_sub_cancel_right]
  simp only [e]
  simp [add_div, sum_div, o, div_mul_eq_mul_div]

theorem tendsto_shift_div (a : ℕ) : Tendsto (fun t : ℕ => ((t - a + 1 : ℕ) : ℝ) / (t + 1 : ℕ)) atTop (𝓝 1) := by
  rw [← tendsto_add_atTop_iff_nat a]
  simpa [add_right_comm] using (tendsto_add_atTop_iff_nat 1).2 (tendsto_natCast_div_add_atTop (a : ℝ))

theorem tendsto_sum_increment (n a : ℕ) : Tendsto (fun t : ℕ =>
    (∑ s ∈ Ico n (t - a), (Y (((s + 1) • h + p) ^ (d + 1)) - Y (((s + 1) • h) ^ (d + 1)))) / (t + 1 : ℕ) ^ (d + 1)) atTop (𝓝 (Y (p * h ^ d))) := by
  have u := tendsto_increment Y h p d
  have w := tendsto_increment LinearMap.id (1 : ℝ) 1 d
  simp only [LinearMap.id_apply, nsmul_eq_mul, mul_one, one_pow, ← Nat.cast_succ] at w
  obtain ⟨f, e⟩ : ∃ f : ℕ → ℝ, ∀ s, Y ((s • h + p) ^ (d + 1)) - Y ((s • h) ^ (d + 1)) = f s := ⟨_, fun _ => rfl⟩
  simp only [e] at u ⊢
  generalize Y (p * h ^ d) = c at *
  have pos (s : ℕ) : 0 < ((s + 1 : ℕ) : ℝ) ^ (d + 1) - s ^ (d + 1) := sub_pos.2 (by gcongr; omega)
  have sum (t) : ∑ s ∈ range t, (((s + 1 : ℕ) : ℝ) ^ (d + 1) - s ^ (d + 1)) = t ^ (d + 1) := by
    rw [sum_range_sub fun s => (s : ℝ) ^ (d + 1)]; simp
  have o : (fun s => f s - c * (((s + 1 : ℕ) : ℝ) ^ (d + 1) - s ^ (d + 1))) =o[atTop] fun s => ((s + 1 : ℕ) : ℝ) ^ (d + 1) - s ^ (d + 1) := by
    refine isLittleO_of_tendsto (fun s e => ((pos s).ne' e).elim) ?_
    have t := (u.div w (by positivity)).sub_const c
    rw [Nat.cast_succ, mul_div_cancel_left₀ _ (by positivity), sub_self] at t
    refine t.congr' ((eventually_ne_atTop 0).mono fun s o => ?_)
    have := pos s
    simp only [Pi.div_apply, Nat.succ_eq_add_one]; field_simp
  have t := (o.sum_range (fun s => (pos s).le) (by simp only [sum]; exact (tendsto_pow_atTop (by simp)).comp tendsto_natCast_atTop_atTop)).tendsto_div_nhds_zero
  simp only [sum_sub_distrib f, ← mul_sum, sum] at t
  have k := (((t.add_const c).comp ((tendsto_add_atTop_nat 1).comp (tendsto_sub_atTop_nat a))).mul ((tendsto_shift_div a).pow (d + 1))).sub <|
    (((tendsto_pow_atTop (n := d + 1) (by simp)).comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)).const_div_atTop (∑ s ∈ range (n + 1), f s)
  simp only [zero_add, one_pow, mul_one, sub_zero] at k
  refine k.congr' ((eventually_ge_atTop (n + a)).mono fun t l => ?_)
  simp only [Function.comp_apply]
  rw [sum_Ico_add' f, sum_Ico_eq_sub _ (by omega), div_pow]
  field_simp
  ring

end Grand.Place
