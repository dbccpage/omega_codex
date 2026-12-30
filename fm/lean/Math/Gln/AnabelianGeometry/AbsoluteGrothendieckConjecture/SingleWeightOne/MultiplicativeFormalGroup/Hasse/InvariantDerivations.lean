import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Hasse.TaylorMap

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open MvPowerSeries Finset

noncomputable section

variable {R : Type*} [CommRing R] {n : ℕ}

theorem sum_zero_or_single {A J : Fin n →₀ ℕ} {i : Fin n} (h : J + A = Finsupp.single i 1) :
    A = 0 ∨ A = Finsupp.single i 1 := by
  classical
  have hk : ∀ k, k ≠ i → A k = 0 := by
    intro k hk
    have := congrArg (fun K : Fin n →₀ ℕ => K k) h
    simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hk] at this
    omega
  have hi : A i ≤ 1 := by
    have := congrArg (fun K : Fin n →₀ ℕ => K i) h
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
    omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with h0 | h1
  · left
    ext k
    by_cases hki : k = i
    · subst hki; simpa using h0
    · simpa using hk k hki
  · right
    ext k
    by_cases hki : k = i
    · subst hki; simpa using h1
    · rw [hk k hki, Finsupp.single_eq_of_ne hki]

theorem mvHasseDerivCommRing_X (A : Fin n →₀ ℕ) (i : Fin n) :
    mvHasseDerivCommRing A (X i : MvPowerSeries (Fin n) R) =
      if A = 0 then X i else if A = Finsupp.single i 1 then 1 else 0 := by
  classical
  split_ifs with h0 h1
  · subst h0; exact mvHasseDerivCommRing_zero _
  · subst h1
    ext J
    rw [coeff_hs, coeff_X, coeff_one]
    by_cases hJ : J = 0
    · subst hJ
      simp
    · rw [if_neg, if_neg hJ, mul_zero]
      intro h
      apply hJ
      have := congrArg (fun K : Fin n →₀ ℕ => K) h
      exact add_eq_right.mp h
  · ext J
    rw [coeff_hs, coeff_X, map_zero, if_neg, mul_zero]
    intro h
    rcases sum_zero_or_single h with h' | h'
    · exact h0 h'
    · exact h1 h'

theorem mvHasseDeriv_X_mul (I : Fin n →₀ ℕ) (i : Fin n) (g : MvPowerSeries (Fin n) R) :
    mvHasseDerivCommRing I (X i * g) =
      X i * mvHasseDerivCommRing I g + (if 1 ≤ I i then mvHasseDerivCommRing (I - Finsupp.single i 1) g else 0) := by
  classical
  rw [mvHasseDerivCommRing_mul]
  simp_rw [mvHasseDerivCommRing_X]
  have hne : (Finsupp.single i 1 : Fin n →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  split_ifs with hI
  · have hle : Finsupp.single i 1 ≤ I := by
      intro k
      by_cases hk : k = i
      · subst hk; simpa using hI
      · simp [Finsupp.single_eq_of_ne hk]
    rw [Finset.sum_eq_add ((0 : Fin n →₀ ℕ), I) (Finsupp.single i 1, I - Finsupp.single i 1)]
    · simp [hne]
    · intro h
      exact hne (congrArg Prod.fst h).symm
    · intro c hc hcne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hc
      rw [if_neg, if_neg, zero_mul]
      · intro h1
        apply hcne.2
        ext1
        · exact h1
        · show c.2 = I - Finsupp.single i 1
          rw [← hc, h1, add_tsub_cancel_left]
      · intro h0
        apply hcne.1
        ext1
        · exact h0
        · show c.2 = I
          rw [← hc, h0, zero_add]
    · intro h
      exact absurd (by rw [Finset.HasAntidiagonal.mem_antidiagonal, zero_add]) h
    · intro h
      exact absurd (by rw [Finset.HasAntidiagonal.mem_antidiagonal, add_tsub_cancel_of_le hle]) h
  · rw [Finset.sum_eq_single ((0 : Fin n →₀ ℕ), I)]
    · simp
    · intro c hc hcne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hc
      rw [if_neg, if_neg, zero_mul]
      · intro h1
        apply hI
        have := congrArg (fun K : Fin n →₀ ℕ => K i) hc
        simp only [Finsupp.add_apply, h1, Finsupp.single_eq_same] at this
        omega
      · intro h0
        apply hcne
        ext1
        · exact h0
        · show c.2 = I
          rw [← hc, h0, zero_add]
    · intro h
      exact absurd (by rw [Finset.HasAntidiagonal.mem_antidiagonal, zero_add]) h

theorem mvHasseDerivCommRing_theta (I : Fin n →₀ ℕ) (i : Fin n) (f : MvPowerSeries (Fin n) R) :
    mvHasseDerivCommRing I ((1 + X i) * pderiv (R := R) i f) =
      (1 + X i) * pderiv (R := R) i (mvHasseDerivCommRing I f) + C (I i : R) * mvHasseDerivCommRing I f := by
  rw [add_mul, one_mul, mvHasseDerivCommRing_add, mvHasseDeriv_X_mul, mvHasseDerivCommRing_pderiv]
  split_ifs with hI
  · rw [mvHasseDerivCommRing_pderiv (I - Finsupp.single i 1), pderiv_hs (I - Finsupp.single i 1) i f,
      tsub_add_cancel_of_le]
    · have : ((I - Finsupp.single i 1 : Fin n →₀ ℕ) i : R) + 1 = (I i : R) := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
        rw [Nat.cast_sub hI]
        ring
      rw [this]
      ring
    · intro k
      by_cases hk : k = i
      · subst hk; simpa using hI
      · simp [Finsupp.single_eq_of_ne hk]
  · have : (I i : R) = 0 := by
      have : I i = 0 := by omega
      rw [this, Nat.cast_zero]
    rw [this, map_zero, zero_mul]
    ring

theorem pderiv_prod_ne (i : Fin n) (m : Fin n →₀ ℕ) (s : Finset (Fin n)) (hs : i ∉ s) :
    pderiv (R := R) i (∏ k ∈ s, (1 + X k : MvPowerSeries (Fin n) R) ^ (m k)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih (fun h => hs (Finset.mem_insert_of_mem h)),
      Derivation.leibniz_pow, map_add, Derivation.map_one_eq_zero, pderiv_X_of_ne]
    · simp
    · intro h
      exact hs (h ▸ Finset.mem_insert_self a s)

theorem theta_onePow (I : Fin n →₀ ℕ) (i : Fin n) :
    (1 + X i) * pderiv (R := R) i (onePlusXPow I : MvPowerSeries (Fin n) R) =
      C (I i : R) * onePlusXPow I := by
  classical
  rw [onePlusXPow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Derivation.leibniz,
    pderiv_prod_ne i I _ (Finset.notMem_erase i _), Derivation.leibniz_pow, map_add,
    Derivation.map_one_eq_zero, pderiv_X_self]
  rcases Nat.eq_zero_or_pos (I i) with h | h
  · rw [h]; simp
  · obtain ⟨m, hm⟩ : ∃ m, I i = m + 1 := ⟨I i - 1, by omega⟩
    rw [hm]
    simp only [zero_add, add_tsub_cancel_right, smul_eq_mul, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one, map_add, map_one, map_natCast, pow_succ]
    ring

theorem invariantHasseDeriv_theta (I : Fin n →₀ ℕ) (i : Fin n) (f : MvPowerSeries (Fin n) R) :
    invariantHasseDeriv I ((1 + X i) * pderiv (R := R) i f) = (1 + X i) * pderiv (R := R) i (invariantHasseDeriv I f) := by
  rw [invariantHasseDeriv, mvHasseDerivCommRing_theta, invariantHasseDeriv, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have h := theta_onePow (R := R) I i
  calc onePlusXPow I * ((1 + X i) * (pderiv (R := R) i) (mvHasseDerivCommRing I f) + C (I i : R) * mvHasseDerivCommRing I f)
      = onePlusXPow I * ((1 + X i) * (pderiv (R := R) i) (mvHasseDerivCommRing I f)) +
          (C (I i : R) * onePlusXPow I) * mvHasseDerivCommRing I f := by ring
    _ = _ := by rw [← h]; ring

theorem invariantHasseDeriv_sum (I : Fin n →₀ ℕ) {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin n) R) :
    invariantHasseDeriv I (∑ k ∈ s, f k) = ∑ k ∈ s, invariantHasseDeriv I (f k) := by
  rw [invariantHasseDeriv, mvHasseDerivCommRing_sum, Finset.mul_sum]
  rfl

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
