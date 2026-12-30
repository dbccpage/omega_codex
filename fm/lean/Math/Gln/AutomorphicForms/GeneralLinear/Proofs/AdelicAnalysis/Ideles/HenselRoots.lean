import Mathlib

namespace GeneralLinearForms.Proofs₂.IdelePowersNearOne

open Metric

variable {K : Type*} [NormedField K]

theorem norm_natCast_le (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (n : ℕ) : ‖(n : K)‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (hu _ _).trans (max_le ih (by simp))

theorem norm_sub_le_max' (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (x y : K) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using hu x (-y)

theorem pow_sub_le (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) {s t : K} (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) (r : ℕ) :
    ‖(1 + s) ^ r - (1 + t) ^ r‖ ≤ ‖s - t‖ := by
  have h1 : ‖1 + s‖ ≤ 1 := (hu 1 s).trans (max_le (by simp) hs)
  have h2 : ‖1 + t‖ ≤ 1 := (hu 1 t).trans (max_le (by simp) ht)
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show (1 + s) ^ (r + 1) - (1 + t) ^ (r + 1) =
      (1 + s) * ((1 + s) ^ r - (1 + t) ^ r) + (1 + t) ^ r * (s - t) by ring]
    refine (hu _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_mul h1 ih (norm_nonneg _) zero_le_one).trans (one_mul _).le
    · rw [norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) h2) (norm_nonneg _)).trans (one_mul _).le

theorem pow_sub_lin (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) {ρ : ℝ} (hρ : ρ ≤ 1) {s t : K}
    (hs : ‖s‖ ≤ ρ) (ht : ‖t‖ ≤ ρ) (r : ℕ) :
    ‖(1 + s) ^ r - (1 + t) ^ r - r * (s - t)‖ ≤ ρ * ‖s - t‖ := by
  have ρ0 : 0 ≤ ρ := (norm_nonneg _).trans hs
  induction r with
  | zero =>
    simp only [pow_zero, sub_self, Nat.cast_zero, zero_mul, norm_zero]
    exact mul_nonneg ρ0 (norm_nonneg _)
  | succ r ih =>
    rw [show (1 + s) ^ (r + 1) - (1 + t) ^ (r + 1) - ((r + 1 : ℕ) : K) * (s - t) =
      ((1 + s) ^ r - (1 + t) ^ r - r * (s - t)) +
        (s * ((1 + s) ^ r - (1 + t) ^ r) + ((1 + t) ^ r - (1 + 0) ^ r) * (s - t)) by push_cast; ring]
    refine (hu _ _).trans (max_le ih ((hu _ _).trans (max_le ?_ ?_)))
    · rw [norm_mul]; exact mul_le_mul hs (pow_sub_le hu (hs.trans hρ) (ht.trans hρ) r) (norm_nonneg _) ρ0
    · rw [norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have := pow_sub_le hu (ht.trans hρ) (by simp : ‖(0:K)‖ ≤ 1) r
      rw [sub_zero] at this; exact this.trans ht

theorem hensel_pow (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) [CompleteSpace K] {r : ℕ} (hr : (r : K) ≠ 0)
    {a : K} (ha : ‖a - 1‖ < ‖(r : K)‖ ^ 2) : ∃ y : K, y ^ r = a ∧ ‖y - 1‖ < 1 := by
  set c := ‖(r : K)‖ with hc
  have c0 : 0 < c := norm_pos_iff.2 hr
  have c1 : c ≤ 1 := norm_natCast_le hu r
  set ρ := ‖a - 1‖ / c with hρ
  have ρ0 : 0 ≤ ρ := div_nonneg (norm_nonneg _) c0.le
  have ρc : ρ < c := by rw [hρ, div_lt_iff₀ c0]; nlinarith
  have ρ1 : ρ ≤ 1 := ρc.le.trans c1
  have hac : ‖a - 1‖ = ρ * c := by rw [hρ, div_mul_cancel₀ _ c0.ne']
  let T : K → K := fun y => y - (y ^ r - a) / r
  have hT1 : ∀ s : K, T (1 + s) - 1 = ((a - 1) - ((1 + s) ^ r - (1 + 0) ^ r - r * (s - 0))) / r := by
    intro s; simp only [T]; field_simp; ring
  have hT2 : ∀ s t : K, T (1 + s) - T (1 + t) = -((1 + s) ^ r - (1 + t) ^ r - r * (s - t)) / r := by
    intro s t; simp only [T]; field_simp; ring
  have hmaps : Set.MapsTo T (closedBall 1 ρ) (closedBall 1 ρ) := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy ⊢
    obtain ⟨s, rfl⟩ : ∃ s, y = 1 + s := ⟨y - 1, by ring⟩
    have hs : ‖s‖ ≤ ρ := by simpa using hy
    rw [hT1, norm_div, div_le_iff₀ c0]
    have h1 := pow_sub_lin (t := (0:K)) hu ρ1 hs (by simpa using ρ0) r
    refine (norm_sub_le_max' hu _ _).trans (max_le hac.le ?_)
    calc _ ≤ ρ * ‖s - 0‖ := h1
      _ ≤ ρ * c := by rw [sub_zero]; exact mul_le_mul_of_nonneg_left (hs.trans ρc.le) ρ0
  have hK : ρ / c < 1 := (div_lt_one c0).2 ρc
  have hlip : ∀ y ∈ closedBall (1:K) ρ, ∀ z ∈ closedBall (1:K) ρ, dist (T y) (T z) ≤ ρ / c * dist y z := by
    intro y hy z hz
    rw [mem_closedBall, dist_eq_norm] at hy hz
    obtain ⟨s, rfl⟩ : ∃ s, y = 1 + s := ⟨y - 1, by ring⟩
    obtain ⟨t, rfl⟩ : ∃ t, z = 1 + t := ⟨z - 1, by ring⟩
    have hs : ‖s‖ ≤ ρ := by simpa using hy
    have ht : ‖t‖ ≤ ρ := by simpa using hz
    rw [dist_eq_norm, dist_eq_norm, hT2, norm_div, norm_neg, div_le_iff₀ c0,
      show 1 + s - (1 + t) = s - t by ring]
    calc _ ≤ ρ * ‖s - t‖ := pow_sub_lin hu ρ1 hs ht r
      _ = ρ / c * ‖s - t‖ * c := by field_simp
  let K' : NNReal := ⟨ρ / c, div_nonneg ρ0 c0.le⟩
  have hcon : ContractingWith K' (hmaps.restrict T _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe, NNReal.coe_one]; exact hK, LipschitzWith.of_dist_le_mul fun y z => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq]
    exact hlip y y.2 z z.2
  obtain ⟨y, hyB, hfix, -⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hmaps hcon
    (mem_closedBall_self ρ0) (edist_ne_top _ _)
  have hfix' : y - (y ^ r - a) / r = y := hfix
  have h0 : (y ^ r - a) / r = 0 := by linear_combination -hfix'
  rw [div_eq_zero_iff, sub_eq_zero] at h0
  refine ⟨y, h0.resolve_right hr, ?_⟩
  rw [mem_closedBall, dist_eq_norm] at hyB
  exact hyB.trans_lt (ρc.trans_le c1)

end GeneralLinearForms.Proofs₂.IdelePowersNearOne
