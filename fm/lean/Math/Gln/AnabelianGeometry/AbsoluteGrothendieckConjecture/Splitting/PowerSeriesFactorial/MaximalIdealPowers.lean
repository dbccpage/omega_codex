import Mathlib

namespace AbsoluteGrothendieck.WeightTowerSplitting.Fact
open MvPowerSeries IsLocalRing

variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ)

def coeffFiltrationIdeal (k : ℕ) : Ideal (MvPowerSeries (Fin n) ℤ_[p]) where
  carrier := {f | ∀ e : Fin n →₀ ℕ, (p : ℤ_[p]) ^ (k - e.degree) ∣ coeff e f}
  add_mem' := by
    intro a b ha hb e
    simpa using dvd_add (ha e) (hb e)
  zero_mem' := by intro e; simp
  smul_mem' := by
    classical
    intro c f hf e
    rw [smul_eq_mul, coeff_mul]
    refine Finset.dvd_sum fun q hq => ?_
    have h1 : q.1 + q.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    have h2 : q.2.degree ≤ e.degree := by rw [← h1, map_add]; omega
    exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans (hf q.2)) _

variable {p n}

theorem mem_coeffFiltrationIdeal {k : ℕ} {f : MvPowerSeries (Fin n) ℤ_[p]} :
    f ∈ coeffFiltrationIdeal p n k ↔ ∀ e : Fin n →₀ ℕ, (p : ℤ_[p]) ^ (k - e.degree) ∣ coeff e f := Iff.rfl

theorem coeffFiltrationIdeal_mul_le (a b : ℕ) : coeffFiltrationIdeal p n a * coeffFiltrationIdeal p n b ≤ coeffFiltrationIdeal p n (a + b) := by
  classical
  refine Ideal.mul_le.mpr fun f hf g hg e => ?_
  rw [coeff_mul]
  refine Finset.dvd_sum fun q hq => ?_
  have h1 : q.1 + q.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  have h2 : e.degree = q.1.degree + q.2.degree := by rw [← h1, map_add]
  refine (pow_dvd_pow _ (?_ : a + b - e.degree ≤ (a - q.1.degree) + (b - q.2.degree))).trans ?_
  · omega
  · rw [pow_add]; exact mul_dvd_mul (hf q.1) (hg q.2)

theorem mem_maximalIdeal_iff_dvd_constantCoeff {f : MvPowerSeries (Fin n) ℤ_[p]} :
    f ∈ maximalIdeal (MvPowerSeries (Fin n) ℤ_[p]) ↔ (p : ℤ_[p]) ∣ constantCoeff f := by
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, ← PadicInt.norm_lt_one_iff_dvd,
    ← PadicInt.mem_nonunits, mem_nonunits_iff]

theorem maximalIdeal_le_coeffFiltrationIdeal_one : maximalIdeal (MvPowerSeries (Fin n) ℤ_[p]) ≤ coeffFiltrationIdeal p n 1 := by
  intro f hf e
  rcases Nat.eq_zero_or_pos e.degree with h | h
  · have he : e = 0 := (Finsupp.degree_eq_zero_iff e).mp h
    subst he
    simpa using (mem_maximalIdeal_iff_dvd_constantCoeff.mp hf)
  · rw [show 1 - e.degree = 0 by omega, pow_zero]; exact one_dvd _

theorem maximalIdeal_pow_le_coeffFiltrationIdeal (k : ℕ) : maximalIdeal (MvPowerSeries (Fin n) ℤ_[p]) ^ k ≤ coeffFiltrationIdeal p n k := by
  induction k with
  | zero => intro f _ e; simp
  | succ k ih =>
    rw [pow_succ]
    exact (Ideal.mul_mono ih maximalIdeal_le_coeffFiltrationIdeal_one).trans (coeffFiltrationIdeal_mul_le k 1)

theorem X_mem_maximalIdeal_padicSeries (i : Fin n) : (X i : MvPowerSeries (Fin n) ℤ_[p]) ∈ maximalIdeal _ := by
  rw [mem_maximalIdeal_iff_dvd_constantCoeff]; simp

theorem C_prime_mem_maximalIdeal : (C (p : ℤ_[p]) : MvPowerSeries (Fin n) ℤ_[p]) ∈ maximalIdeal _ := by
  rw [mem_maximalIdeal_iff_dvd_constantCoeff]; simp

theorem exists_eq_sum_X_mul_of_coeff_eq_zero (k : ℕ) (g : MvPowerSeries (Fin n) ℤ_[p])
    (hg : ∀ e : Fin n →₀ ℕ, e.degree < k + 1 → coeff e g = 0) :
    ∃ b : Fin n → MvPowerSeries (Fin n) ℤ_[p], g = ∑ i, X i * b i ∧
      ∀ i (e : Fin n →₀ ℕ), e.degree < k → coeff e (b i) = 0 := by
  classical
  let b : Fin n → MvPowerSeries (Fin n) ℤ_[p] := fun i e =>
    if (∀ j < i, e j = 0) then coeff (e + Finsupp.single i 1) g else 0
  have hb : ∀ i e, coeff e (b i) =
      if (∀ j < i, e j = 0) then coeff (e + Finsupp.single i 1) g else 0 := fun _ _ => rfl
  refine ⟨b, ?_, ?_⟩
  · ext e
    simp only [map_sum, X, coeff_monomial_mul, one_mul]
    by_cases he : e = 0
    · subst he
      rw [hg 0 (by simp)]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      rw [if_neg]
      intro hle
      have := hle i
      simp at this
    · have hne : (Finset.univ.filter fun j => e j ≠ 0).Nonempty := by
        obtain ⟨j, hj⟩ : ∃ j, e j ≠ 0 := by
          by_contra hc; push Not at hc; exact he (Finsupp.ext hc)
        exact ⟨j, by simp [hj]⟩
      set i0 := (Finset.univ.filter fun j => e j ≠ 0).min' hne with hi0
      have hi0m : e i0 ≠ 0 := by
        have := Finset.min'_mem _ hne
        simpa using this
      have hlt : ∀ j, j < i0 → e j = 0 := by
        intro j hj
        by_contra hc
        have := Finset.min'_le (Finset.univ.filter fun j => e j ≠ 0) j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hc⟩)
        exact absurd hj (not_lt.mpr (hi0 ▸ this))
      rw [Finset.sum_eq_single i0]
      · rw [if_pos, hb, if_pos, tsub_add_cancel_of_le]
        · intro j; by_cases hj : j = i0
          · rw [hj]; simp; omega
          · simp [Ne.symm hj]
        · intro j hj
          simp [(ne_of_lt hj), hlt j hj]
        · intro j; by_cases hj : j = i0
          · rw [hj]; simp; omega
          · simp [Ne.symm hj]
      · intro i _ hi
        split_ifs with hle
        · rw [hb, if_neg]
          have hei : e i ≠ 0 := by
            have := hle i; simp at this; omega
          have hle' : i0 ≤ i := Finset.min'_le (Finset.univ.filter fun j => e j ≠ 0) i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hei⟩)
          have hlt' : i0 < i := lt_of_le_of_ne hle' (Ne.symm hi)
          intro hall
          have := hall i0 hlt'
          simp [Ne.symm hi] at this
          exact hi0m this
        · rfl
      · intro h; exact absurd (Finset.mem_univ i0) h
  · intro i e he
    rw [hb]
    split_ifs
    · apply hg
      rw [map_add, Finsupp.degree_single]; omega
    · rfl

theorem N_le_step (k : ℕ) :
    coeffFiltrationIdeal p n (k + 1) ≤ maximalIdeal (MvPowerSeries (Fin n) ℤ_[p]) * coeffFiltrationIdeal p n k := by
  classical
  intro f hf
  choose c hc using hf
  let a : MvPowerSeries (Fin n) ℤ_[p] := fun e =>
    if e.degree ≤ k then (p : ℤ_[p]) ^ (k - e.degree) * c e else 0
  have ha : ∀ e, coeff e a = if e.degree ≤ k then (p : ℤ_[p]) ^ (k - e.degree) * c e else 0 :=
    fun _ => rfl
  obtain ⟨b, hb, hb0⟩ := exists_eq_sum_X_mul_of_coeff_eq_zero k (f - C (p : ℤ_[p]) * a) (by
    intro e he
    rw [map_sub, coeff_C_mul, ha, if_pos (by omega), hc e, ← mul_assoc, ← pow_succ']
    rw [show k - e.degree + 1 = k + 1 - e.degree by omega]; simp)
  have hf : f = C (p : ℤ_[p]) * a + ∑ i, X i * b i := by rw [← hb]; ring
  rw [hf]
  refine Ideal.add_mem _ (Ideal.mul_mem_mul C_prime_mem_maximalIdeal ?_)
    (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (X_mem_maximalIdeal_padicSeries i) ?_)
  · intro e
    rw [ha]
    split_ifs
    · exact dvd_mul_right _ _
    · exact dvd_zero _
  · intro e
    by_cases he : e.degree < k
    · rw [hb0 i e he]; exact dvd_zero _
    · rw [show k - e.degree = 0 by omega, pow_zero]; exact one_dvd _

theorem coeffFiltrationIdeal_le_maximalIdeal_pow (k : ℕ) : coeffFiltrationIdeal p n k ≤ maximalIdeal (MvPowerSeries (Fin n) ℤ_[p]) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    exact (N_le_step k).trans (Ideal.mul_mono_right ih)

theorem maximalIdeal_pow_eq_coeffFiltrationIdeal (k : ℕ) : maximalIdeal (MvPowerSeries (Fin n) ℤ_[p]) ^ k = coeffFiltrationIdeal p n k :=
  le_antisymm (maximalIdeal_pow_le_coeffFiltrationIdeal k) (coeffFiltrationIdeal_le_maximalIdeal_pow k)

end AbsoluteGrothendieck.WeightTowerSplitting.Fact
