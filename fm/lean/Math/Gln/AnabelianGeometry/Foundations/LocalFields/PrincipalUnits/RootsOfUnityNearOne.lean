import Mathlib
noncomputable section
namespace PadicSections.G.CyclicCoverCharacterSums

theorem padicComplex_norm_prime_lt_one {l : ℕ} [Fact l.Prime] : ‖(l : ℂ_[l])‖ < 1 := by
  have h := PadicComplex.norm_extends' (p := l) (l : ℚ_[l])
  rw [map_natCast, PadicComplex.coe_natCast, Padic.norm_p] at h
  rw [h]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)

theorem norm_sub_one_pow_sub_le_norm_prime {l : ℕ} [Fact l.Prime] (hl : l ≠ 2) (w : ℂ_[l]) (hw : ‖w‖ ≤ 1) :
    ‖(w - 1) ^ l - (w ^ l - 1)‖ ≤ ‖(l : ℂ_[l])‖ := by
  have hp : l.Prime := Fact.out
  have hodd : Odd l := hp.odd_of_ne_two hl
  have e := add_pow w (-1 : ℂ_[l]) l
  rw [← sub_eq_add_neg] at e
  rw [e, Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, Nat.sub_zero, Nat.sub_self,
    Nat.choose_self, hodd.neg_one_pow]
  rw [show ∀ A : ℂ_[l], -1 + A + w ^ l - (w ^ l - 1) = A from fun A => by ring]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
  intro i hi
  rw [Finset.mem_Ico] at hi
  obtain ⟨c, hc⟩ := hp.dvd_choose_self (by omega) hi.2
  rw [hc, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, mul_one, Nat.cast_mul, norm_mul]
  have h1 : ‖w‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg _) hw
  have h2 : ‖(c : ℂ_[l])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ c
  have h3 := norm_nonneg (l : ℂ_[l])
  calc ‖w‖ ^ i * (‖(l : ℂ_[l])‖ * ‖(c : ℂ_[l])‖) ≤ 1 * (‖(l : ℂ_[l])‖ * 1) := by gcongr
    _ = _ := by ring

theorem norm_sub_one_lt_one_of_pow_prime_pow_eq_one₇ {l : ℕ} [Fact l.Prime] (hl : l ≠ 2) : ∀ (k : ℕ) (w : ℂ_[l]), w ^ l ^ k = 1 → ‖w - 1‖ < 1 := by
  have hp : l.Prime := Fact.out
  intro k
  induction k with
  | zero => intro w h; simp at h; simp [h]
  | succ k ih =>
    intro w h
    have hw : ‖w‖ = 1 := by
      have := congrArg norm h
      rw [norm_pow, norm_one] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ hp.ne_zero)).1 this
    have h1 : ‖w ^ l - 1‖ < 1 := ih (w ^ l) (by rw [← pow_mul, ← pow_succ']; exact h)
    have h2 := norm_sub_one_pow_sub_le_norm_prime hl w hw.le
    have h3 : ‖(w - 1) ^ l‖ < 1 := by
      have := IsUltrametricDist.norm_add_le_max ((w - 1) ^ l - (w ^ l - 1)) (w ^ l - 1)
      rw [sub_add_cancel] at this
      exact this.trans_lt (max_lt (h2.trans_lt padicComplex_norm_prime_lt_one) h1)
    rw [norm_pow] at h3
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero).1 h3

end PadicSections.G.CyclicCoverCharacterSums
