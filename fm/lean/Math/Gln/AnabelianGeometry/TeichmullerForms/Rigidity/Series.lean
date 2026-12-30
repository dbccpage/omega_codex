import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Rigidity

section laurent
open HahnSeries
variable {𝕜 : Type*} [Field 𝕜] {a : LaurentSeries 𝕜}

theorem laurent_coeff_derivative (a : LaurentSeries 𝕜) (n : ℤ) :
    (LaurentSeries.derivative 𝕜 a).coeff n = (n + 1) * a.coeff (n + 1) := by
  simp

theorem laurent_derivative_mul (a b : LaurentSeries 𝕜) :
    LaurentSeries.derivative 𝕜 (a * b) =
      LaurentSeries.derivative 𝕜 a * b + a * LaurentSeries.derivative 𝕜 b := by
  let θ (a : LaurentSeries 𝕜) := single 1 1 * LaurentSeries.derivative 𝕜 a
  have hθ (a : LaurentSeries 𝕜) (n : ℤ) : (θ a).coeff n = n * a.coeff n := by
    simp [θ, coeff_single_mul]
  have hs (a : LaurentSeries 𝕜) : (θ a).support ⊆ a.support := fun n hn =>
    right_ne_zero_of_mul (hθ a n ▸ hn : (n : 𝕜) * a.coeff n ≠ 0)
  have h : θ (a * b) = θ a * b + a * θ b := by
    ext n
    rw [hθ, coeff_add, coeff_mul_left' a.isPWO_support (hs a),
      coeff_mul_right' b.isPWO_support (hs b), coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain rfl : i.1 + i.2 = n := by simp_all
    rw [hθ, hθ, Int.cast_add]
    ring
  refine mul_left_cancel₀ (single_ne_zero (a := 1) one_ne_zero) (h.trans ?_)
  simp only [θ]
  ring

theorem laurent_order_nonneg_iff : 0 ≤ a.order ↔ ∀ n < 0, a.coeff n = 0 := by
  obtain rfl | ha := eq_or_ne a 0
  · simp
  · exact le_order_iff_forall ha

theorem laurent_order_coe_nonneg (a : PowerSeries 𝕜) : 0 ≤ (a : LaurentSeries 𝕜).order :=
  laurent_order_nonneg_iff.2 fun n hn => by simp [PowerSeries.coeff_coe, hn]

theorem laurent_order_inv (a : LaurentSeries 𝕜) : a⁻¹.order = -a.order := by
  obtain rfl | ha := eq_or_ne a 0
  · simp
  · rw [eq_neg_iff_add_eq_zero, ← order_mul (inv_ne_zero ha) ha, inv_mul_cancel₀ ha, order_one]

theorem laurent_order_derivative_nonneg (ha : 0 ≤ a.order) :
    0 ≤ (LaurentSeries.derivative 𝕜 a).order := by
  refine laurent_order_nonneg_iff.2 fun n hn => ?_
  obtain rfl | h := eq_or_ne n (-1)
  · simp
  · rw [laurent_coeff_derivative, coeff_eq_zero_of_lt_order (by omega), mul_zero]

theorem laurent_order_derivative [CharZero 𝕜] (ha : a.order ≠ 0) :
    (LaurentSeries.derivative 𝕜 a).order = a.order - 1 := by
  have h0 : a ≠ 0 := by rintro rfl; simp at ha
  have h : (LaurentSeries.derivative 𝕜 a).coeff (a.order - 1) ≠ 0 := by simp [ha, h0]
  refine (order_le_of_coeff_ne_zero h).antisymm <|
    (le_order_iff_forall (ne_zero_of_coeff_ne_zero h)).2 fun n hn => ?_
  rw [laurent_coeff_derivative, coeff_eq_zero_of_lt_order (by omega), mul_zero]

end laurent

open PowerSeries in
theorem exists_taylorExpansion {k R : Type*} [Field k] [CommRing R] [IsDomain R] (ι : k →+* R)
    {t : R} (h0 : t ≠ 0) (ht : ¬IsUnit t) (h : ∀ f, ∃ c f', f = ι c + t * f') :
    ∃ ψ : R →+* k⟦X⟧, (∀ c, ψ (ι c) = C c) ∧ ψ t = X := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : R → k⟦X⟧, ∀ c f, ψ (ι c + t * f) = C c + X * ψ f := by
    choose ε S h using h
    refine ⟨fun f => mk fun n => ε (S^[n] f), fun c f => ?_⟩
    have h := h (ι c + t * f)
    have hε : ε (ι c + t * f) = c := by
      by_contra hc
      refine ht (isUnit_of_dvd_unit ⟨f - S (ι c + t * f), ?_⟩ ((sub_ne_zero.2 hc).isUnit.map ι))
      rw [map_sub]
      linear_combination -h
    have hS : S (ι c + t * f) = f := by simpa [hε, h0] using h.symm
    ext (_ | n) <;> simp [hε, hS]
  have zero : ψ 0 = 0 := by
    by_contra hne
    have : (X : k⟦X⟧) = 1 := by simpa [hne] using (hψ 0 0).symm
    simpa using congrArg constantCoeff this
  have const (c : k) : ψ (ι c) = C c := by simpa [zero] using hψ c 0
  have one : ψ 1 = 1 := by simpa using const 1
  have dvd (n : ℕ) (x y z : R) : X ^ n ∣ ψ (x * y + z) - (ψ x * ψ y + ψ z) := by
    induction n generalizing x y z with
    | zero => simp
    | succ n ih =>
      obtain ⟨⟨a, x, rfl⟩, ⟨b, y, rfl⟩, c, z, rfl⟩ := And.intro (h x) (And.intro (h y) (h z))
      obtain ⟨w, hw⟩ := (ih x (ι b + t * y) (ι a * y + z)).add (ih (ι a) y z)
      rw [show (ι a + t * x) * (ι b + t * y) + (ι c + t * z) =
        ι (a * b + c) + t * (x * (ι b + t * y) + (ι a * y + z)) by rw [map_add, map_mul]; ring]
      simp only [hψ, const] at hw ⊢
      exact ⟨w, by rw [map_add, map_mul]; linear_combination X * hw⟩
  have key (x y z : R) : ψ (x * y + z) = ψ x * ψ y + ψ z :=
    sub_eq_zero.1 (ext fun n => X_pow_dvd_iff.1 (dvd (n + 1) x y z) n n.lt_succ_self)
  exact ⟨⟨⟨⟨ψ, one⟩, fun x y => by simpa [zero] using key x y 0⟩, zero,
    fun x y => by simpa [one] using key 1 x y⟩, const, by simpa [one] using hψ 0 1⟩

end MainClauses.AnabelianReciprocity.Forms.Rigidity
