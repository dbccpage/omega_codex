import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Statements.IntermediateStatements

namespace AbsoluteGrothendieck.SecondMomentModules.Pure

noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

theorem padicInt_norm_eq_of_norm_sub_lt {a b : ℤ_[p]} (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have h1 : ‖a‖ ≤ max ‖a - b‖ ‖b‖ := by
    have := PadicInt.nonarchimedean (a - b) b
    rwa [sub_add_cancel] at this
  have h2 : ‖b‖ ≤ max ‖b - a‖ ‖a‖ := by
    have := PadicInt.nonarchimedean (b - a) a
    rwa [sub_add_cancel] at this
  rw [norm_sub_rev] at h2
  rcases le_max_iff.1 h2 with h3 | h3
  · exact absurd h3 (not_le.2 h)
  · exact le_antisymm (by rw [max_eq_right h.le] at h1; exact h1) h3

theorem prime_zpow_neg_two_lt_inv_lt_one : (p : ℝ) ^ (-2 : ℤ) < (p : ℝ)⁻¹ ∧ (p : ℝ)⁻¹ < 1 ∧ 0 < (p : ℝ) ^ (-2 : ℤ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have e : (p : ℝ) ^ (-2 : ℤ) = ((p : ℝ) ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
  rw [e]
  refine ⟨?_, inv_lt_one_of_one_lt₀ (by linarith), by positivity⟩
  exact inv_strictAnti₀ (by positivity) (by nlinarith)

theorem padicInt_norm_pow_sub_one_le₃ (q : ℤ_[p]) (n : ℕ) : ‖q ^ n - 1‖ ≤ ‖q - 1‖ := by
  rw [← geom_sum_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)

theorem geom_sub (q : ℤ_[p]) (n : ℕ) :
    ‖(∑ i ∈ Finset.range n, q ^ i) - (n : ℤ_[p])‖ ≤ ‖q - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (∑ i ∈ Finset.range (n + 1), q ^ i) - ((n + 1 : ℕ) : ℤ_[p]) =
        ((∑ i ∈ Finset.range n, q ^ i) - (n : ℤ_[p])) + (q ^ n - 1) := by
      rw [Finset.sum_range_succ]; push_cast; ring
    rw [e]
    exact (PadicInt.nonarchimedean _ _).trans (max_le ih (padicInt_norm_pow_sub_one_le₃ p q n))

theorem padicInt_norm_natCast_eq_one_of_not_dvd₂ {n : ℕ} (h : ¬ p ∣ n) : ‖(n : ℤ_[p])‖ = 1 := by
  refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h1 => h ?_)
  have := (PadicInt.norm_int_lt_one_iff_dvd (p := p) (n : ℤ)).1 (by exact_mod_cast h1)
  exact_mod_cast this

theorem padicInt_norm_pow_sub_one_eq_mul (n : ℕ) : ∀ q : ℤ_[p], ‖q - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) →
    ‖q ^ n - 1‖ = ‖(n : ℤ_[p])‖ * ‖q - 1‖ := by
  obtain ⟨b1, b2, b3⟩ := prime_zpow_neg_two_lt_inv_lt_one p
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q hq
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    by_cases hd : p ∣ n
    · obtain ⟨m, rfl⟩ := hd
      have hm : m < p * m := by
        have : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
        nlinarith [hp.out.two_le]
      have hS : ‖∑ i ∈ Finset.range p, q ^ i‖ = ‖(p : ℤ_[p])‖ := by
        refine padicInt_norm_eq_of_norm_sub_lt p (lt_of_le_of_lt ((geom_sub p q p).trans hq) ?_)
        rw [PadicInt.norm_p]; exact b1
      have hqp : ‖q ^ p - 1‖ = ‖(p : ℤ_[p])‖ * ‖q - 1‖ := by
        rw [← geom_sum_mul, norm_mul, hS]
      have hqp2 : ‖q ^ p - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
        rw [hqp]
        exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans hq
      rw [pow_mul, ih m hm (q ^ p) hqp2, hqp, Nat.cast_mul, norm_mul]
      ring
    · have h1 := padicInt_norm_natCast_eq_one_of_not_dvd₂ p hd
      have hS : ‖∑ i ∈ Finset.range n, q ^ i‖ = ‖(n : ℤ_[p])‖ := by
        refine padicInt_norm_eq_of_norm_sub_lt p (lt_of_le_of_lt ((geom_sub p q n).trans hq) ?_)
        rw [h1]; exact b1.trans b2
      rw [← geom_sum_mul, norm_mul, hS]

theorem padicInt_norm_one_add_pow_sub_linear_le_sq (v : ℤ_[p]) (n : ℕ) : ‖((1 + v) ^ n - 1) - (n : ℤ_[p]) * v‖ ≤ ‖v‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : ((1 + v) ^ (n + 1) - 1) - ((n + 1 : ℕ) : ℤ_[p]) * v =
        (1 + v) * (((1 + v) ^ n - 1) - (n : ℤ_[p]) * v) + (n : ℤ_[p]) * v ^ 2 := by
      push_cast; ring
    rw [e]
    refine (PadicInt.nonarchimedean _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans ih
    · rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)

theorem E1_thm : E1_Cut p := by
  intro E hE
  obtain ⟨hc, hadd, hU, h1⟩ := hE
  have hU' : ∀ t, ‖E t - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) := fun t => hU t
  obtain ⟨b1, b2, b3⟩ := prime_zpow_neg_two_lt_inv_lt_one p
  have hne : ∀ t, E t ≠ 0 := by
    intro t h0
    have := hU' t
    rw [h0, zero_sub, norm_neg, norm_one] at this
    linarith
  have hE0 : E 0 = 1 := by
    have h := hadd 0 0
    rw [add_zero] at h
    have h' : E 0 * (E 0 - 1) = 0 := by rw [mul_sub, ← h]; ring
    rcases mul_eq_zero.1 h' with h2 | h2
    · exact absurd h2 (hne 0)
    · exact sub_eq_zero.1 h2
  have hpow : ∀ (n : ℕ) (t : ℤ_[p]), E (n * t) = E t ^ n := by
    intro n t
    induction n with
    | zero => simp [hE0]
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hadd, ih, pow_succ]
  have hnorm : ∀ t, ‖E t - 1‖ = ‖t‖ * ‖E 1 - 1‖ := by
    intro t
    refine PadicInt.denseRange_natCast.induction_on t
      (isClosed_eq (continuous_norm.comp (hc.sub continuous_const))
        (continuous_norm.mul continuous_const)) ?_
    intro n
    have h := hpow n 1
    rw [mul_one] at h
    rw [h]
    exact padicInt_norm_pow_sub_one_eq_mul p n (E 1) (hU' 1)
  have hd1 : ‖E 1 - 1‖ ≠ 0 := by
    rw [norm_ne_zero_iff, sub_ne_zero]; exact h1
  refine ⟨?_, hpow, hnorm, ?_⟩
  · intro s t hst
    have h := hadd (s - t) t
    rw [sub_add_cancel, hst] at h
    have h2 : E (s - t) = 1 := by
      have h3 : E (s - t) * E t = 1 * E t := by rw [← h, one_mul]
      exact mul_right_cancel₀ (hne t) h3
    have h4 := hnorm (s - t)
    rw [h2, sub_self, norm_zero] at h4
    have h5 : ‖s - t‖ = 0 := by
      rcases mul_eq_zero.1 h4.symm with h6 | h6
      · exact h6
      · exact absurd h6 hd1
    exact sub_eq_zero.1 (norm_eq_zero.1 h5)
  · intro w s
    refine PadicInt.denseRange_natCast.induction_on w
      (isClosed_le (continuous_norm.comp (((hc.comp (continuous_id.mul continuous_const)).sub
        continuous_const).sub (continuous_id.mul continuous_const))) continuous_const) ?_
    intro n
    have h := padicInt_norm_one_add_pow_sub_linear_le_sq p (E s - 1) n
    rw [add_sub_cancel] at h
    rw [hpow n s]
    exact h

end
end AbsoluteGrothendieck.SecondMomentModules.Pure
