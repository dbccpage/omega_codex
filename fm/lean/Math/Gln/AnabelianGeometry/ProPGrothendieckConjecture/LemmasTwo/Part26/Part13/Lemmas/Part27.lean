import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part10

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Filter

theorem pow_le_pow_mul_max_pow_of_recurrence {p : ℕ} (hp : 1 ≤ p) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) {Z : ℝ} (n : ℕ)
    (h : ∀ i < n, a (i + 1) ^ p ≤ p * max (a i) Z ^ p) : a n ^ p ≤ p ^ n * max (a 0) Z ^ p := by
  have P1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have m0 : 0 ≤ max (a 0) Z := (ha 0).trans (le_max_left _ _)
  induction n with
  | zero => simpa using pow_le_pow_left₀ (ha 0) (le_max_left _ Z) p
  | succ n ih =>
    have ih' := ih fun i hi => h i (by omega)
    have h1 : (1 : ℝ) ≤ (p : ℝ) ^ n := one_le_pow₀ P1
    have h2 : max (a n) Z ^ p ≤ p ^ n * max (a 0) Z ^ p := by
      rcases le_total (a n) Z with l | l
      · rw [max_eq_right l]
        have h3 : Z ^ p ≤ max (a 0) Z ^ p := pow_le_pow_left₀ ((ha n).trans l) (le_max_right _ _) p
        nlinarith [pow_nonneg m0 p]
      · rw [max_eq_left l]; exact ih'
    calc a (n + 1) ^ p ≤ p * max (a n) Z ^ p := h n (by omega)
      _ ≤ p * (p ^ n * max (a 0) Z ^ p) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = p ^ (n + 1) * max (a 0) Z ^ p := by ring

theorem sz_gr {p s : ℕ} (hp : 3 ≤ p) (hs : 3 ≤ s) (A : ℕ → ℝ) (hA : ∀ j, 0 ≤ A j) {X : ℝ}
    (hX : 0 ≤ X) (h : ∀ j, A (j + 1) ^ p ≤ p ^ s * max (A j) (X * p ^ (j + 1)) ^ p) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ j in atTop, A j * ((p : ℝ)⁻¹) ^ ((s - 1) * j) ≤ ε := by
  have P1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have P0 : (0 : ℝ) < p := by linarith
  have r0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 P0
  have r1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ P1
  have pr : (p : ℝ) * (p : ℝ)⁻¹ = 1 := mul_inv_cancel₀ P0.ne'
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨t, ht⟩ : ∃ t, s' * p = (s' + 1) + 1 + t := Nat.exists_eq_add_of_le
    (calc s' + 1 + 1 ≤ s' * 3 := by omega
      _ ≤ s' * p := Nat.mul_le_mul_left _ hp)
  obtain ⟨t', ht'⟩ : ∃ t', s' * p = p + 1 + t' := Nat.exists_eq_add_of_le
    (calc p + 1 ≤ 2 * p := by omega
      _ ≤ s' * p := Nat.mul_le_mul_right _ (by omega))
  have c1 : (p : ℝ) ^ (s' + 1) * ((p : ℝ)⁻¹) ^ (s' * p) ≤ (p : ℝ)⁻¹ := by
    have e : (p : ℝ) ^ (s' + 1) * ((p : ℝ)⁻¹) ^ (s' + 1 + 1 + t)
        = ((p : ℝ) * (p : ℝ)⁻¹) ^ (s' + 1) * ((p : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ t) := by ring
    rw [ht, e, pr, one_pow, one_mul]
    exact mul_le_of_le_one_right r0.le (pow_le_one₀ r0.le r1.le)
  have c2 : (p : ℝ) ^ p * ((p : ℝ)⁻¹) ^ (s' * p) ≤ (p : ℝ)⁻¹ := by
    have e : (p : ℝ) ^ p * ((p : ℝ)⁻¹) ^ (p + 1 + t')
        = ((p : ℝ) * (p : ℝ)⁻¹) ^ p * ((p : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ t') := by ring
    rw [ht', e, pr, one_pow, one_mul]
    exact mul_le_of_le_one_right r0.le (pow_le_one₀ r0.le r1.le)
  have c3 : ((p : ℝ)⁻¹) ^ (s' * p) ≤ (p : ℝ)⁻¹ := by
    refine le_trans ?_ c1
    exact le_mul_of_one_le_left (pow_nonneg r0.le _) (one_le_pow₀ P1.le)
  generalize hc : ((p : ℝ)⁻¹) ^ (s' * p) = c at c1 c2 c3
  have cc0 : 0 ≤ c := by rw [← hc]; positivity
  have K0 : 0 ≤ (p : ℝ) ^ (s' + 1) * max (A 0) (X * p) ^ p := by
    have := (hA 0).trans (le_max_left (A 0) (X * p)); positivity
  have cl : ∀ j, A j ^ p * c ^ j ≤ (p : ℝ) ^ (s' + 1) * max (A 0) (X * p) ^ p * ((p : ℝ)⁻¹) ^ j := by
    intro j
    induction j with
    | zero =>
      simp only [pow_zero, mul_one]
      have h1 := pow_le_pow_left₀ (hA 0) (le_max_left (A 0) (X * p)) p
      have h2 : (1 : ℝ) ≤ (p : ℝ) ^ (s' + 1) := one_le_pow₀ P1.le
      nlinarith [pow_nonneg ((hA 0).trans (le_max_left (A 0) (X * p))) p]
    | succ j ih =>
      have h1 := h j
      rcases le_total (A j) (X * p ^ (j + 1)) with l | l
      · rw [max_eq_right l] at h1
        have e1 : (p : ℝ) ^ (s' + 1) * (X * p ^ (j + 1)) ^ p * c ^ (j + 1)
            = ((p : ℝ) ^ (s' + 1) * (X * p) ^ p) * ((p : ℝ) ^ p * c) ^ j * c := by ring
        have h2 : (X * p) ^ p ≤ max (A 0) (X * p) ^ p :=
          pow_le_pow_left₀ (by positivity) (le_max_right _ _) p
        have h3 : ((p : ℝ) ^ p * c) ^ j ≤ ((p : ℝ)⁻¹) ^ j :=
          pow_le_pow_left₀ (by positivity) c2 j
        calc A (j + 1) ^ p * c ^ (j + 1)
            ≤ (p : ℝ) ^ (s' + 1) * (X * p ^ (j + 1)) ^ p * c ^ (j + 1) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = ((p : ℝ) ^ (s' + 1) * (X * p) ^ p) * ((p : ℝ) ^ p * c) ^ j * c := e1
          _ ≤ ((p : ℝ) ^ (s' + 1) * max (A 0) (X * p) ^ p) * ((p : ℝ)⁻¹) ^ j * (p : ℝ)⁻¹ := by
              gcongr
          _ = _ := by ring
      · rw [max_eq_left l] at h1
        calc A (j + 1) ^ p * c ^ (j + 1) ≤ (p : ℝ) ^ (s' + 1) * A j ^ p * c ^ (j + 1) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = ((p : ℝ) ^ (s' + 1) * c) * (A j ^ p * c ^ j) := by ring
          _ ≤ (p : ℝ)⁻¹ * ((p : ℝ) ^ (s' + 1) * max (A 0) (X * p) ^ p * ((p : ℝ)⁻¹) ^ j) :=
              mul_le_mul c1 ih (mul_nonneg (pow_nonneg (hA j) p) (pow_nonneg cc0 j)) r0.le
          _ = _ := by ring
  have tz : Tendsto (fun j : ℕ => (p : ℝ) ^ (s' + 1) * max (A 0) (X * p) ^ p * ((p : ℝ)⁻¹) ^ j)
      atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r0.le r1).const_mul
      ((p : ℝ) ^ (s' + 1) * max (A 0) (X * p) ^ p)
  filter_upwards [tz.eventually (gt_mem_nhds (pow_pos hε p))] with j hj
  refine le_of_pow_le_pow_left₀ (by omega : p ≠ 0) hε.le ?_
  have e2 : (A j * ((p : ℝ)⁻¹) ^ (s' * j)) ^ p = A j ^ p * c ^ j := by
    rw [← hc, mul_pow, ← pow_mul, ← pow_mul]; congr 2; ring
  rw [e2]; exact (cl j).trans hj.le
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
