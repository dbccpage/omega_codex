import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.TwistedTateBound.CyclotomicTower

noncomputable section

namespace AbsoluteGrothendieck.UniformSenBounds.Core.TwistedTateBound

open Finset

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem padicInt_norm_natCast_eq_one_of_not_dvd {j : ℕ} (hj : ¬ p ∣ j) : ‖(j : ℤ_[p])‖ = 1 := by
  have h1 : ‖(j : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
  refine le_antisymm h1 (not_lt.1 fun hlt => hj ?_)
  have : ‖((j : ℤ) : ℤ_[p])‖ < 1 := by exact_mod_cast hlt
  rw [PadicInt.norm_int_lt_one_iff_dvd] at this
  exact_mod_cast this

theorem geom_norm {u : ℤ_[p]} (hu : ‖u - 1‖ < 1) {j : ℕ} (hj : ¬ p ∣ j) :
    ‖∑ l ∈ range j, u ^ l‖ = 1 := by
  have hs : ‖∑ l ∈ range j, (u ^ l - 1)‖ < 1 := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0, Finset.sum_range_zero, norm_zero]; exact one_pos
    · obtain ⟨l, hl, hmax⟩ := Finset.exists_max_image (range j) (fun l => ‖u ^ l - 1‖)
        (Finset.nonempty_range_iff.2 hpos.ne')
      refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (norm_nonneg (u ^ l - 1)) fun l' hl' => hmax l' hl') ?_
      exact lt_of_le_of_lt (padicInt_norm_pow_sub_one_le₂ u l) hu
  have e : ∑ l ∈ range j, u ^ l = (j : ℤ_[p]) + ∑ l ∈ range j, (u ^ l - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_one]; ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
    (by rw [padicInt_norm_natCast_eq_one_of_not_dvd hj]; exact hs.ne'), padicInt_norm_natCast_eq_one_of_not_dvd hj,
    max_eq_left hs.le]

theorem pow_coprime {u : ℤ_[p]} (hu : ‖u - 1‖ < 1) {j : ℕ} (hj : ¬ p ∣ j) :
    ‖u ^ j - 1‖ = ‖u - 1‖ := by
  have e : u ^ j - 1 = (∑ l ∈ range j, u ^ l) * (u - 1) := (geom_sum_mul u j).symm
  rw [e, norm_mul, geom_norm hu hj, one_mul]

theorem norm_pow_sub_one_eq_zpow_neg_add (hp2 : p ≠ 2) {i : ℕ} (hi : 1 ≤ i) :
    ∃ k : ℕ, ∀ (u : ℤ_[p]) (n : ℕ), 1 ≤ n → ‖u - 1‖ = (p : ℝ) ^ (-(n : ℤ)) →
      ‖u ^ i - 1‖ = (p : ℝ) ^ (-((n + k : ℕ) : ℤ)) := by
  obtain ⟨k, j, hj, hij⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : i ≠ 0) p
    hp.out.one_lt.ne'
  refine ⟨k, fun u n hn hu => ?_⟩
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hlt : ‖u - 1‖ < 1 := by
    rw [hu]; exact zpow_lt_one_of_neg₀ hp1 (by omega)
  have huj : ‖u ^ j - 1‖ = (p : ℝ) ^ (-(n : ℤ)) := by rw [pow_coprime hlt hj, hu]
  have := AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.lifting_the_exponent_norm_pow_prime_pow_sub_one hp2 hn huj k
  rw [hij, mul_comm, pow_mul]
  exact this

end AbsoluteGrothendieck.UniformSenBounds.Core.TwistedTateBound
