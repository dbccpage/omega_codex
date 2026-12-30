import Mathlib

noncomputable section

namespace Grand.Scalar

open Real Finset
open scoped BigOperators FourierTransform

variable {n : ℕ} {Y ρ : ℝ} {t : Fin n → ℤ}

def cube (n : ℕ) (Y : ℝ) : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Icc (-⌊Y⌋) ⌊Y⌋

theorem mem_cube_iff : t ∈ cube n Y ↔ ∀ i, |(t i : ℝ)| ≤ Y := by
  simp only [cube, Fintype.mem_piFinset, mem_Icc, ← abs_le]; simp only [Int.le_floor, Int.cast_abs]

theorem mem_cube (h : 0 ≤ Y) : t ∈ cube n Y ↔ ‖t‖ ≤ Y := mem_cube_iff.trans (pi_norm_le_iff_of_nonneg h (x := t)).symm

theorem cube_nonempty (h : 0 ≤ Y) : (cube n Y).Nonempty := ⟨0, by simpa [mem_cube h]⟩

theorem card_cube (h : 0 ≤ Y) : (#(cube n Y) : ℝ) = (2 * ⌊Y⌋ + 1) ^ n := by
  have p := Int.floor_nonneg.2 h
  have : (#(Icc (-⌊Y⌋) ⌊Y⌋) : ℤ) = 2 * ⌊Y⌋ + 1 := by simp; omega
  rw [cube, Fintype.card_piFinset_const]; exact_mod_cast congrArg (· ^ n) this

theorem card_cube_le (h : 0 ≤ Y) : (#(cube n Y) : ℝ) ≤ (2 * Y + 1) ^ n := by
  have := Int.floor_nonneg.2 h
  grw [card_cube h, Int.floor_le Y]

theorem le_card_cube (h : 0 ≤ Y) : ((Y + 1) / 2) ^ n ≤ #(cube n Y) := by
  have : (0 : ℝ) ≤ ⌊Y⌋ := mod_cast Int.floor_nonneg.2 h
  rw [card_cube h]; gcongr; linarith [Int.lt_floor_add_one Y]

theorem card_near_le {η : Fin n → ℝ} {L : Finset (Fin n → ℤ)} (p : 0 ≤ ρ) (h : ∀ l ∈ L, ∀ i, |l i - η i| ≤ ρ) : (#L : ℝ) ≤ (4 * ρ + 1) ^ n := by
  obtain rfl | ⟨k, m⟩ := L.eq_empty_or_nonempty
  · simp; positivity
  have : #L ≤ #(cube n (2 * ρ)) := card_le_card_of_injOn (· - k) (fun l a => mem_cube_iff.2 fun i => by
    have := h l a i; have := h k m i; simp only [Pi.sub_apply, Int.cast_sub]; grind) sub_left_injective.injOn
  grw [this, card_cube_le (by positivity)]; ring_nf; rfl

theorem half_le_kernel {η : Fin n → ℝ} {l : Fin n → ℤ} (y : 0 ≤ Y) (s : n * (ρ * Y) ≤ 1 / 8) (h : ∀ i, |l i - η i| ≤ ρ) :
    1 / 2 ≤ ‖𝔼 t ∈ cube n Y, (𝐞 (∑ i, η i * t i) : ℂ)‖ := by
  grw [← Complex.re_le_norm, Complex.re_expect]
  refine le_expect (cube_nonempty y) fun t m => ?_
  have a : |∑ i, (l i - η i) * t i| ≤ 1 / 8 := by
    grw [abs_sum_le_sum_abs, sum_le_card_nsmul univ _ (ρ * Y) fun i _ => (abs_mul ..).trans_le
      (mul_le_mul_of_nonneg (h i) (mem_cube_iff.1 m i) (abs_nonneg _) y)]
    simpa using s
  have b : |2 * π * ∑ i, (l i - η i) * t i| ≤ 1 := by grw [abs_mul, a, abs_of_pos two_pi_pos, pi_le_four]; norm_num
  rw [fourierChar_apply, Complex.exp_ofReal_mul_I_re, show 2 * π * ∑ i, η i * t i = (l ⬝ᵥ t : ℤ) * (2 * π) - 2 * π * ∑ i, (l i - η i) * t i by
    simp [dotProduct, sub_mul]; ring, cos_int_mul_two_pi_sub]
  grw [← one_sub_sq_div_two_le_cos, (sq_le_one_iff_abs_le_one _).2 b]; norm_num

theorem sum_rpow_le {a b : ℝ} (p : 0 ≤ a) (l : a < b) : ∃ A > 0, ∀ {β : Type} (s : Finset β) (m ρ : β → ℝ) (c : ℝ), (∀ i, 0 ≤ m i) → (∀ i, 0 ≤ ρ i) →
    (∀ R ≥ 1, ∑ i ∈ s with ρ i ≤ R, m i ≤ c * R ^ a) → ∑ i ∈ s, m i * (1 + ρ i) ^ (-b) ≤ A * c := by
  have q : (2 : ℝ) ^ (a - b) < 1 := rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  refine ⟨2 ^ a * (1 - 2 ^ (a - b))⁻¹, by have := sub_pos.2 q; positivity, fun s m ρ c u w h => ?_⟩
  have z : 0 ≤ c := by simpa using (sum_nonneg fun i _ => u i).trans (h 1 le_rfl)
  choose k lo hi using fun i => exists_nat_pow_near (le_add_of_nonneg_right (w i)) one_lt_two
  rw [← sum_fiberwise_of_maps_to (g := k) fun _ => mem_image_of_mem k]
  grw [← sum_le_hasSum (s.image k) (fun _ _ => by positivity) (hasSum_geometric_of_lt_one (by positivity) q)]
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun j _ => ?_
  calc _ ≤ ∑ i ∈ s with k i = j, m i * (2 ^ j) ^ (-b) := sum_le_sum fun i e =>
        mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by positivity) ((mem_filter.1 e).2 ▸ lo i) (by linarith)) (u i)
    _ ≤ (∑ i ∈ s with ρ i ≤ 2 ^ (j + 1), m i) * (2 ^ j) ^ (-b) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun i _ e => by rw [← e]; linarith [hi i])
          fun i _ _ => u i) (by positivity)
    _ ≤ _ := by
        grw [h _ (one_le_pow₀ one_le_two)]
        rw [pow_succ, mul_rpow (by positivity) zero_le_two, rpow_pow_comm zero_le_two, sub_eq_add_neg, rpow_add (by positivity)]
        exact le_of_eq (by ring)

end Grand.Scalar
