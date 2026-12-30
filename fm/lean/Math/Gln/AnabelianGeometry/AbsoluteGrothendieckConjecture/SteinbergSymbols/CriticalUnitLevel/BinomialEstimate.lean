import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.CriticalUnitLevel.Norms
namespace AbsoluteGrothendieck.LocalSteinbergForms.FilB
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [IsUltrametricDist K]

theorem norm_pow_succ_sub_pow_succ_le_mul_pow {a b : K} {R : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (k : ℕ) :
    ‖a ^ (k + 1) - b ^ (k + 1)‖ ≤ ‖a - b‖ * R ^ k := by
  have hR : 0 ≤ R := (norm_nonneg _).trans ha
  induction k with
  | zero => simp
  | succ k ih =>
    have e : a ^ (k + 1 + 1) - b ^ (k + 1 + 1) = a * (a ^ (k + 1) - b ^ (k + 1)) + (a - b) * b ^ (k + 1) := by
      ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖a‖ * ‖a ^ (k + 1) - b ^ (k + 1)‖ ≤ R * (‖a - b‖ * R ^ k) :=
            mul_le_mul ha ih (norm_nonneg _) hR
        _ = ‖a - b‖ * R ^ (k + 1) := by ring
    · rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb _) (norm_nonneg _)

theorem norm_natCast_choose_prime_le {k : ℕ} (hk0 : k ≠ 0) (hkp : k < p) : ‖((p.choose k : ℕ) : K)‖ ≤ ‖(p : K)‖ := by
  obtain ⟨q, hq⟩ := hp.out.dvd_choose_self hk0 hkp
  rw [hq, Nat.cast_mul, norm_mul]
  calc ‖(p : K)‖ * ‖(q : K)‖ ≤ ‖(p : K)‖ * 1 :=
        mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_natCast_le_one K q) (norm_nonneg _)
    _ = ‖(p : K)‖ := mul_one _

theorem one_add_pow_eq_sum_pow_mul_choose (a : K) : (1 + a) ^ p = ∑ m ∈ Finset.range (p + 1), a ^ m * (p.choose m : K) := by
  rw [add_comm, add_pow]; simp

theorem norm_one_add_pow_sub_sub_linear_le {a b : K} {R : ℝ} (hR : R ≤ 1) (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    ‖(1 + a) ^ p - (1 + b) ^ p - p * (a - b)‖ ≤ ‖a - b‖ * max (‖(p : K)‖ * R) (R ^ (p - 1)) := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans ha
  have hp1 : 1 < p := hp.out.one_lt
  set T : ℕ → K := fun m => (a ^ m - b ^ m) * (p.choose m : K) - if m = 1 then p * (a - b) else 0
  have hsum : (1 + a) ^ p - (1 + b) ^ p - p * (a - b) = ∑ m ∈ Finset.range (p + 1), T m := by
    simp only [T, Finset.sum_sub_distrib, sub_mul, one_add_pow_eq_sum_pow_mul_choose]
    rw [Finset.sum_ite_eq' (Finset.range (p + 1)) 1 (fun _ => (p : K) * (a - b)),
      if_pos (Finset.mem_range.2 (by omega))]
  rw [hsum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (norm_nonneg _) (le_max_of_le_right (pow_nonneg hR0 _))) ?_
  intro m hm
  have hm' : m ≤ p := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  have hM : 0 ≤ ‖a - b‖ * max (‖(p : K)‖ * R) (R ^ (p - 1)) :=
    mul_nonneg (norm_nonneg _) (le_max_of_le_right (pow_nonneg hR0 _))
  rcases Nat.lt_or_ge m 2 with h2 | h2
  · interval_cases m
    · simp [T]; exact hM
    · simp [T]; rw [show (a - b) * (p : K) - p * (a - b) = 0 by ring, norm_zero]; exact hM
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hT : T (k + 1) = (a ^ (k + 1) - b ^ (k + 1)) * (p.choose (k + 1) : K) := by
      simp [T]; omega
    rw [hT, norm_mul]
    have h1 := norm_pow_succ_sub_pow_succ_le_mul_pow ha hb k
    rcases Nat.lt_or_ge (k + 1) p with h3 | h3
    · have hc := norm_natCast_choose_prime_le (K := K) (p := p) (by omega) h3
      have hRk : R ^ k ≤ R := pow_le_of_le_one hR0 hR (by omega)
      calc ‖a ^ (k + 1) - b ^ (k + 1)‖ * ‖((p.choose (k + 1) : ℕ) : K)‖ ≤ (‖a - b‖ * R) * ‖(p : K)‖ :=
            mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left hRk (norm_nonneg _))) hc (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) hR0)
        _ = ‖a - b‖ * (‖(p : K)‖ * R) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)
    · have hkp : k + 1 = p := le_antisymm hm' h3
      have hk : k = p - 1 := by omega
      rw [hkp, Nat.choose_self, Nat.cast_one, norm_one, mul_one]
      rw [hkp, hk] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))

theorem norm_one_add_pow_sub_one_add_pow_le {a b : K} {R : ℝ} (hR : R ≤ 1) (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    ‖(1 + a) ^ p - (1 + b) ^ p‖ ≤ ‖a - b‖ * max ‖(p : K)‖ (R ^ (p - 1)) := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans ha
  have e : (1 + a) ^ p - (1 + b) ^ p = ((1 + a) ^ p - (1 + b) ^ p - p * (a - b)) + p * (a - b) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((norm_one_add_pow_sub_sub_linear_le hR ha hb).trans ?_) ?_)
  · refine mul_le_mul_of_nonneg_left (max_le_max ?_ le_rfl) (norm_nonneg _)
    calc ‖(p : K)‖ * R ≤ ‖(p : K)‖ * 1 := mul_le_mul_of_nonneg_left hR (norm_nonneg _)
      _ = _ := mul_one _
  · rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)

end
end AbsoluteGrothendieck.LocalSteinbergForms.FilB
