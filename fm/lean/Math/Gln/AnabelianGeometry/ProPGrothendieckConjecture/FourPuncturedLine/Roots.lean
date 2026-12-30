import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.MovingPointInvolution

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine
open Filter Polynomial

variable (p : ℕ) [Fact p.Prime]

private lemma exists_unit_mul_one_sub_eq (c : ℚ_[p]) (hc : ‖c‖ < 1) : ∃ u : ℚ_[p], ‖u‖ = 1 ∧ u * (1 - u) = c := by
  let c' : ℤ_[p] := ⟨c, hc.le⟩
  have h : ‖(X ^ 2 - X + C c' : ℤ_[p][X]).aeval (1 : ℤ_[p])‖ <
      ‖(X ^ 2 - X + C c' : ℤ_[p][X]).derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
    have e1 : (X ^ 2 - X + C c' : ℤ_[p][X]).aeval (1 : ℤ_[p]) = c' := by simp
    have e2 : (X ^ 2 - X + C c' : ℤ_[p][X]).derivative.aeval (1 : ℤ_[p]) = 1 := by
      simp
    rw [e1, e2, norm_one, one_pow]; exact hc
  obtain ⟨u, hu, hn, -⟩ := hensels_lemma h
  have e2 : (X ^ 2 - X + C c' : ℤ_[p][X]).derivative.aeval (1 : ℤ_[p]) = 1 := by
    simp
  rw [e2, norm_one] at hn
  have hu' : u ^ 2 - u + c' = 0 := by simpa using hu
  have hn' : ‖(u : ℚ_[p]) - 1‖ < 1 := by
    have : ((u - 1 : ℤ_[p]) : ℚ_[p]) = u - 1 := by simp
    rw [← this]; exact hn
  refine ⟨u, ?_, ?_⟩
  · have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (u : ℚ_[p]) - 1) (y := 1)
      (by rw [norm_one]; exact hn'.ne)
    rw [sub_add_cancel, norm_one, max_eq_right hn'.le] at this
    exact this
  · have := congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) hu'
    simp only [PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_zero] at this
    have h2 : ((c' : ℤ_[p]) : ℚ_[p]) = c := rfl
    rw [h2] at this
    linear_combination -this

private lemma padic_norm_sub_eq_of_norm_lt {a b : ℚ_[p]} (h : ‖b‖ < ‖a‖) : ‖a - b‖ = ‖a‖ := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a) (y := -b)
    (by rw [norm_neg]; exact h.ne')
  rw [sub_eq_add_neg, this, norm_neg, max_eq_left h.le]

private lemma exists_roots_with_norm_ne (x s : ℚ_[p]) (hx : x ≠ 0) (h1 : 1 < ‖s‖) (h2 : ‖x‖ < ‖s‖) (β : ℕ) (hβ : β ≠ 0) :
    ∃ z w : ℚ_[p], z * w = x ∧ z + w = s ∧ z ≠ 1 ∧ w ≠ 1 ∧
      ‖z ^ β * (z - x) * (w - 1)‖ ≠ ‖w ^ β * (w - x) * (z - 1)‖ := by
  have hs0 : 0 < ‖s‖ := by linarith
  have hs : s ≠ 0 := norm_pos_iff.mp hs0
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨u, hu, he⟩ := exists_unit_mul_one_sub_eq p (x / s ^ 2) (by
    rw [norm_div, norm_pow, div_lt_one (by positivity)]; nlinarith)
  have hzw : s * u * (s * (1 - u)) = x := by
    have : s * u * (s * (1 - u)) = s ^ 2 * (u * (1 - u)) := by ring
    rw [this, he]; field_simp
  have hz : ‖s * u‖ = ‖s‖ := by rw [norm_mul, hu, mul_one]
  have hw : ‖s‖ * ‖s * (1 - u)‖ = ‖x‖ := by rw [← hzw, norm_mul (s * u), hz]
  have hw0 := norm_nonneg (s * (1 - u))
  have hw1 : ‖s * (1 - u)‖ < 1 := by nlinarith
  have hwx : ‖s * (1 - u)‖ < ‖x‖ := by
    by_contra hh
    push Not at hh
    nlinarith
  refine ⟨s * u, s * (1 - u), hzw, by ring, ?_, ?_, ?_⟩
  · intro h; rw [h, norm_one] at hz; linarith
  · intro h; rw [h, norm_one] at hw1; linarith
  · generalize s * u = z at *
    generalize s * (1 - u) = w at *
    have a1 : ‖z - x‖ = ‖s‖ := by rw [padic_norm_sub_eq_of_norm_lt p (by linarith), hz]
    have a2 : ‖w - 1‖ = 1 := by rw [norm_sub_rev, padic_norm_sub_eq_of_norm_lt p (by simpa using hw1), norm_one]
    have a3 : ‖w - x‖ = ‖x‖ := by rw [norm_sub_rev, padic_norm_sub_eq_of_norm_lt p hwx]
    have a4 : ‖z - 1‖ = ‖s‖ := by rw [padic_norm_sub_eq_of_norm_lt p (by rw [norm_one]; linarith), hz]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, a1, a2, a3, a4, hz, mul_one]
    have b1 : ‖s‖ ≤ ‖s‖ ^ β := le_self_pow₀ h1.le hβ
    have b2 : ‖w‖ ^ β ≤ 1 := pow_le_one₀ hw0 hw1.le
    have b3 : ‖w‖ ^ β * ‖x‖ < ‖s‖ ^ β := by nlinarith
    exact (mul_lt_mul_of_pos_right b3 hs0).ne'

theorem frequentSlopeSolutions_holds : FrequentSlopeSolutions p := by
  intro x hx hx1
  have hp : p.Prime := Fact.out
  have ht : Tendsto (fun k : ℕ => p ^ k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hp.one_lt
  have h0 : 0 < ‖1 - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx1.symm)
  have ht' : Tendsto (fun k : ℕ => ‖1 - x‖ * (p : ℝ) ^ k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hp.one_lt)).const_mul_atTop h0
  refine ht.frequently (Eventually.frequently ?_)
  filter_upwards [ht'.eventually_gt_atTop (1 + ‖x‖ + ‖1 + x‖)] with k hk
  have hb : ((p ^ k : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast pow_ne_zero k hp.ne_zero
  have hn : ‖(1 - x) / ((p ^ k : ℕ) : ℚ_[p])‖ = ‖1 - x‖ * (p : ℝ) ^ k := by
    rw [norm_div, Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
  have hs := norm_sub_le (1 + x + (1 - x) / ((p ^ k : ℕ) : ℚ_[p])) (1 + x)
  rw [add_sub_cancel_left, hn] at hs
  have := norm_nonneg x
  obtain ⟨z, w, a, b, c⟩ := exists_roots_with_norm_ne p x (1 + x + (1 - x) / ((p ^ k : ℕ) : ℚ_[p])) hx
    (by linarith) (by linarith) (p ^ k) (pow_ne_zero k hp.ne_zero)
  refine ⟨z, w, a, ?_, c⟩
  rw [b, mul_add _ (1 + x), mul_div_cancel₀ _ hb]; ring

end ProPGrothendieck.FourPuncturedLine
