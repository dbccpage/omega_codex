import Mathlib
set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs.AdicAbsoluteValue₂

open Classical

variable {R : Type} [CommRing R] [IsDomain R]

noncomputable def halfPowMultiplicity (x z : R) : ℝ := if z = 0 then 0 else (1 / 2) ^ multiplicity x z

omit [IsDomain R] in
theorem finiteMultiplicity_of_ne_zero {x : R} (h : ∀ z : R, (∀ n, x ^ n ∣ z) → z = 0) {z : R} (hz : z ≠ 0) : FiniteMultiplicity x z := by
  by_contra hf
  exact hz (h z (FiniteMultiplicity.not_iff_forall.1 hf))

omit [IsDomain R] in
theorem halfPowMultiplicity_zero (x : R) : halfPowMultiplicity x 0 = 0 := by simp [halfPowMultiplicity]

omit [IsDomain R] in
theorem halfPowMultiplicity_of_ne_zero (x : R) {z : R} (hz : z ≠ 0) : halfPowMultiplicity x z = (1 / 2) ^ multiplicity x z := by simp [halfPowMultiplicity, hz]

omit [IsDomain R] in
theorem halfPowMultiplicity_nonneg (x z : R) : 0 ≤ halfPowMultiplicity x z := by
  by_cases hz : z = 0
  · rw [hz, halfPowMultiplicity_zero]
  · rw [halfPowMultiplicity_of_ne_zero x hz]; positivity

omit [IsDomain R] in
theorem pow_dvd_iff_halfPowMultiplicity_le_key {x : R} (h : ∀ z : R, (∀ n, x ^ n ∣ z) → z = 0) (z : R) (n : ℕ) :
    x ^ n ∣ z ↔ halfPowMultiplicity x z ≤ (1 / 2) ^ n := by
  by_cases hz : z = 0
  · rw [hz, halfPowMultiplicity_zero]
    exact ⟨fun _ => by positivity, fun _ => dvd_zero _⟩
  · rw [halfPowMultiplicity_of_ne_zero x hz, (finiteMultiplicity_of_ne_zero h hz).pow_dvd_iff_le_multiplicity,
      pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)]

theorem halfPowMultiplicity_mul {x : R} (hp : Prime x) (h : ∀ z : R, (∀ n, x ^ n ∣ z) → z = 0) (a b : R) :
    halfPowMultiplicity x (a * b) = halfPowMultiplicity x a * halfPowMultiplicity x b := by
  by_cases ha : a = 0
  · rw [ha, zero_mul, halfPowMultiplicity_zero, zero_mul]
  by_cases hb : b = 0
  · rw [hb, mul_zero, halfPowMultiplicity_zero, mul_zero]
  rw [halfPowMultiplicity_of_ne_zero x ha, halfPowMultiplicity_of_ne_zero x hb, halfPowMultiplicity_of_ne_zero x (mul_ne_zero ha hb), multiplicity_mul hp (finiteMultiplicity_of_ne_zero h (mul_ne_zero ha hb)), pow_add]

omit [IsDomain R] in
theorem halfPowMultiplicity_add_le_of_le {x : R} (h : ∀ z : R, (∀ n, x ^ n ∣ z) → z = 0) (a b : R) (ha : a ≠ 0) (hab : halfPowMultiplicity x b ≤ halfPowMultiplicity x a) :
    halfPowMultiplicity x (a + b) ≤ halfPowMultiplicity x a := by
  rw [halfPowMultiplicity_of_ne_zero x ha] at hab ⊢
  rw [← pow_dvd_iff_halfPowMultiplicity_le_key h] at hab ⊢
  exact dvd_add (pow_multiplicity_dvd x a) hab

omit [IsDomain R] in
theorem halfPowMultiplicity_add_le {x : R} (h : ∀ z : R, (∀ n, x ^ n ∣ z) → z = 0) (a b : R) : halfPowMultiplicity x (a + b) ≤ halfPowMultiplicity x a + halfPowMultiplicity x b := by
  by_cases ha : a = 0
  · rw [ha, zero_add, halfPowMultiplicity_zero, zero_add]
  by_cases hb : b = 0
  · rw [hb, add_zero, halfPowMultiplicity_zero, add_zero]
  have h1 := halfPowMultiplicity_nonneg x a
  have h2 := halfPowMultiplicity_nonneg x b
  rcases le_total (halfPowMultiplicity x b) (halfPowMultiplicity x a) with h3 | h3
  · linarith [halfPowMultiplicity_add_le_of_le h a b ha h3]
  · have := halfPowMultiplicity_add_le_of_le h b a hb h3
    rw [add_comm b a] at this
    linarith

noncomputable def adicAbsoluteValue₃ {x : R} (hp : Prime x) (h : ∀ z : R, (∀ n, x ^ n ∣ z) → z = 0) : AbsoluteValue R ℝ where
  toFun := halfPowMultiplicity x
  map_mul' := halfPowMultiplicity_mul hp h
  nonneg' := halfPowMultiplicity_nonneg x
  eq_zero' z := ⟨fun hz => by
      by_contra h0
      rw [halfPowMultiplicity_of_ne_zero x h0] at hz
      exact absurd hz (by positivity), fun hz => by rw [hz, halfPowMultiplicity_zero]⟩
  add_le' := halfPowMultiplicity_add_le h

theorem halfPowMultiplicity_self {x : R} (hp : Prime x) (h : ∀ z : R, (∀ n, x ^ n ∣ z) → z = 0) : halfPowMultiplicity x x = 1 / 2 := by
  rw [halfPowMultiplicity_of_ne_zero x hp.ne_zero, multiplicity_self (finiteMultiplicity_of_ne_zero h hp.ne_zero), pow_one]

omit [IsDomain R] in
theorem halfPowMultiplicity_eq_one_of_not_dvd {x y : R} (h : ∀ z : R, (∀ n, x ^ n ∣ z) → z = 0) (hy : ¬ x ∣ y) : halfPowMultiplicity x y = 1 := by
  have h0 : y ≠ 0 := fun h => hy (h ▸ dvd_zero x)
  rw [halfPowMultiplicity_of_ne_zero x h0, (multiplicity_eq_zero (finiteMultiplicity_of_ne_zero h h0)).2 hy, pow_zero]

end HilbertianFields.HilbertianProofs.AdicAbsoluteValue₂
