import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTowerBound.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTowerBound.Projection
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTowerBound.Statement

noncomputable section

namespace AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Finset

theorem twistedOperatorLowerBound_holds_atEveryPrime (p : ℕ) [hp : Fact (Nat.Prime p)] : twistedOperatorLowerBoundAtEveryPrime p := by
  intro hp2 ζ hζ hc hT n m hn2 hnm γ hγ t ht
  have hn := one_le_two.trans hn2
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by positivity
  set s := twistedPowerOperator γ 1 t - t with hs
  have hs' : algebraMap ℚ_[p] ℂ_[p] ((inertiaCyclotomicChar p γ : ℤ_[p]) : ℚ_[p]) * (γ • t) - t = s := by
    rw [hs, twistedPowerOperator_one]; rfl
  rw [hs']
  have hsK : s ∈ completedMaxUnramifiedAdjoin p (ζ m) := sub_mem (twistedPowerOperator_mem hζ γ 1 m ht) ht
  have hRex : ∀ j, ∃ r : ℂ_[p], 1 ≤ j → j ≤ m →
      r ∈ completedMaxUnramifiedAdjoin p (ζ j) ∧ hasNoConstantTerm ζ j m (t - r) := by
    intro j
    by_cases h : 1 ≤ j ∧ j ≤ m
    · obtain ⟨r, hr, -, hV⟩ := exists_hasNoConstantTerm_sub_norm_le hT h.1 h.2 ht
      exact ⟨r, fun _ _ => ⟨hr, hV⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose R hR using hRex
  have hQex : ∀ j, ∃ q : ℂ_[p], 1 ≤ j → j ≤ m →
      q ∈ completedMaxUnramifiedAdjoin p (ζ j) ∧ ‖q‖ ≤ p * ‖s‖ ∧ hasNoConstantTerm ζ j m (s - q) := by
    intro j
    by_cases h : 1 ≤ j ∧ j ≤ m
    · obtain ⟨q, hq, hqn, hV⟩ := exists_hasNoConstantTerm_sub_norm_le hT h.1 h.2 hsK
      exact ⟨q, fun _ _ => ⟨hq, hqn, hV⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Q hQ using hQex
  have hRQ : ∀ j, 1 ≤ j → j ≤ m → Q j = twistedPowerOperator γ 1 (R j) - R j := fun j h1 h2 =>
    projection_twistedPowerOperator_sub hζ hc hT h1 h2 γ (hR j h1 h2).1 (hR j h1 h2).2 (hQ j h1 h2).1 (hQ j h1 h2).2.2
  have hRm : R m = t := by
    have h1 : 1 ≤ m := hn.trans hnm
    have := hasNoConstantTerm_unique hT h1 le_rfl (sub_mem ht (hR m h1 le_rfl).1) (hR m h1 le_rfl).2
    exact (sub_eq_zero.1 this).symm
  have hA : ‖R n‖ ≤ (p : ℝ) ^ (n + 1) * ‖s‖ := by
    have hfixn : γ • ζ n = ζ n := by
      rw [inertiaCyclotomicChar_cyc n (ζ n) (hζ n).pow_eq_one, toZMod_one hγ.le, zmod_prime_pow_val_one hn, pow_one]
    have hRnK := (hR n hn hnm).1
    have hfix : γ • R n = R n := smul_eq_self_of_mem_adjoinUnramifiedClosure γ hfixn hRnK
    have hc1 : ‖cyclotomicCharacterValue γ - 1‖ = (p : ℝ) ^ (-(n : ℤ)) := by
      have e : cyclotomicCharacterValue γ - 1 =
          algebraMap ℚ_[p] ℂ_[p] (((inertiaCyclotomicChar p γ : ℤ_[p]) - 1 : ℤ_[p]) : ℚ_[p]) := by
        rw [cyclotomicCharacterValue, PadicInt.coe_sub, PadicInt.coe_one, map_sub, map_one]
      rw [e, padicComplex_norm_algebraMap, PadicInt.padic_norm_e_of_padicInt, hγ]
    have hQn := (hQ n hn hnm).2.1
    rw [hRQ n hn hnm, twistedPowerOperator_one, hfix, ← sub_one_mul, norm_mul, hc1] at hQn
    have hpn : (p : ℝ) ^ n * (p : ℝ) ^ (-(n : ℤ)) = 1 := by
      rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hp0.ne')]
    calc ‖R n‖ = (p : ℝ) ^ n * ((p : ℝ) ^ (-(n : ℤ)) * ‖R n‖) := by rw [← mul_assoc, hpn, one_mul]
      _ ≤ (p : ℝ) ^ n * (p * ‖s‖) := by gcongr
      _ = (p : ℝ) ^ (n + 1) * ‖s‖ := by ring
  have hB : ∀ k ∈ range (m - n), ‖R (n + (k + 1)) - R (n + k)‖ ≤ (p : ℝ) ^ 3 * ‖s‖ := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hi : 1 ≤ n + k := by omega
    have him : n + k + 1 ≤ m := by omega
    rw [← add_assoc]
    have hR1 := hR (n + k + 1) (by omega) him
    have hR0 := hR (n + k) hi (by omega)
    have hx : R (n + k + 1) - R (n + k) ∈ completedMaxUnramifiedAdjoin p (ζ (n + k + 1)) :=
      sub_mem hR1.1 (completedMaxUnramifiedAdjoin_mono hc (by omega) hR0.1)
    have hxV : hasNoConstantTerm ζ (n + k) m (R (n + k + 1) - R (n + k)) := by
      have := hasNoConstantTerm_sub hR0.2 (hasNoConstantTerm_down hT hc hi him hR1.2)
      rwa [sub_sub_sub_cancel_left] at this
    have hst := norm_le_of_no_constant_term_atEveryPrime hp2 hζ hc hT hn2 (by omega : n ≤ n + k) him γ hγ hx hxV
    have e : twistedPowerOperator γ 1 (R (n + k + 1) - R (n + k)) - (R (n + k + 1) - R (n + k)) =
        Q (n + k + 1) - Q (n + k) := by
      rw [hRQ _ (by omega) him, hRQ _ hi (by omega), twistedPowerOperator_sub]; ring
    rw [e] at hst
    have hQd : ‖Q (n + k + 1) - Q (n + k)‖ ≤ p * ‖s‖ := by
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact (hQ _ (by omega) him).2.1
      · rw [norm_neg]; exact (hQ _ hi (by omega)).2.1
    calc _ ≤ (p : ℝ) ^ 2 * ‖Q (n + k + 1) - Q (n + k)‖ := hst
      _ ≤ (p : ℝ) ^ 2 * (p * ‖s‖) := by gcongr
      _ = (p : ℝ) ^ 3 * ‖s‖ := by ring
  have htele := Finset.sum_range_sub (fun k => R (n + k)) (m - n)
  simp only [Nat.add_sub_cancel' hnm, add_zero, hRm] at htele
  have ht' : t = R n + ∑ k ∈ range (m - n), (R (n + (k + 1)) - R (n + k)) := by
    rw [htele]; ring
  have hs0 := norm_nonneg s
  have h3 : (p : ℝ) ^ 3 ≤ (p : ℝ) ^ (n + 3) := pow_le_pow_right₀ hp1.le (by omega)
  have h1 : (p : ℝ) ^ (n + 1) ≤ (p : ℝ) ^ (n + 3) := pow_le_pow_right₀ hp1.le (by omega)
  rw [ht']
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact hA.trans (by gcongr)
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k hk => ?_
    exact (hB k hk).trans (by gcongr)

end AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower
