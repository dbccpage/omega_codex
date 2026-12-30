import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.TorsionDivision.Radius

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.E

open AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.D Polynomial

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def onePlusXPowSubOne (N : ℕ) : ℂ_[p][X] := (X + 1) ^ N - 1

theorem complexPadic_norm_sub_le_max (a b : ℂ_[p]) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]
  exact IsUltrametricDist.norm_add_le_max _ _

def monomialDivQuotRem (N : ℕ) : ℕ → ℂ_[p][X] × ℂ_[p][X]
  | 0 => (0, 1)
  | j + 1 => (X * (monomialDivQuotRem N j).1 + C ((monomialDivQuotRem N j).2.coeff (N - 1)),
      X * (monomialDivQuotRem N j).2 - C ((monomialDivQuotRem N j).2.coeff (N - 1)) * onePlusXPowSubOne p N)

theorem monomialDivQuotRem_succ (N j : ℕ) : monomialDivQuotRem p N (j + 1) =
    (X * (monomialDivQuotRem p N j).1 + C ((monomialDivQuotRem p N j).2.coeff (N - 1)),
      X * (monomialDivQuotRem p N j).2 - C ((monomialDivQuotRem p N j).2.coeff (N - 1)) * onePlusXPowSubOne p N) := rfl

theorem monomialDivQuotRem_eq (N j : ℕ) :
    (X : ℂ_[p][X]) ^ j = onePlusXPowSubOne p N * (monomialDivQuotRem p N j).1 + (monomialDivQuotRem p N j).2 := by
  induction j with
  | zero => simp [monomialDivQuotRem]
  | succ j ih => rw [monomialDivQuotRem_succ, pow_succ, ih]; ring

theorem onePlusXPowSubOne_coeff (N e : ℕ) :
    (onePlusXPowSubOne p N).coeff e = ((N.choose e : ℕ) : ℂ_[p]) - if e = 0 then 1 else 0 := by
  rw [onePlusXPowSubOne, coeff_sub, coeff_X_add_one_pow, coeff_one]

theorem coeff_monomialDivQuotRem_snd_eq_zero {N : ℕ} (hN : 0 < N) (j : ℕ) :
    ∀ e, N ≤ e → (monomialDivQuotRem p N j).2.coeff e = 0 := by
  induction j with
  | zero => intro e he; simp [monomialDivQuotRem, coeff_one]; omega
  | succ j ih =>
    intro e he
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    rw [monomialDivQuotRem_succ, coeff_sub, coeff_X_mul, coeff_C_mul, onePlusXPowSubOne_coeff, if_neg (by omega)]
    rcases Nat.lt_or_ge N (e' + 1) with h | h
    · rw [ih e' (by omega), Nat.choose_eq_zero_of_lt h]; simp
    · have h1 : e' + 1 = N := by omega
      have h2 : e' = N - 1 := by omega
      rw [h1, Nat.choose_self, h2]; simp

theorem monomialDivQuotRem_bound {N : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : 0 < ρ)
    (hW : ∀ l, ‖(onePlusXPowSubOne p N).coeff l‖ * ρ ^ l ≤ ρ ^ N) (hK : 1 ≤ (p : ℝ) * ρ ^ N) (j : ℕ) :
    (∀ l, ‖(monomialDivQuotRem p N j).2.coeff l‖ * ρ ^ l ≤ ρ ^ j) ∧
      ∀ l, ‖(monomialDivQuotRem p N j).1.coeff l‖ * ρ ^ l ≤ (p : ℝ) * ρ ^ j := by
  have hp0 : (0 : ℝ) ≤ p := by positivity
  induction j with
  | zero =>
    refine ⟨fun l => ?_, fun l => ?_⟩
    · simp only [monomialDivQuotRem, coeff_one, pow_zero]
      split_ifs with h
      · subst h; simp
      · simp
    · simp [monomialDivQuotRem, hp0]
  | succ j ih =>
    obtain ⟨ihR, ihQ⟩ := ih
    set R := (monomialDivQuotRem p N j).2
    set Q := (monomialDivQuotRem p N j).1
    set r := R.coeff (N - 1)
    have hNe : ρ ^ N = ρ ^ (N - 1) * ρ := by rw [← pow_succ]; congr 1; omega
    have hr : ‖r‖ * ρ ^ N ≤ ρ ^ (j + 1) := by
      rw [hNe, ← mul_assoc, pow_succ]
      exact mul_le_mul_of_nonneg_right (ihR (N - 1)) hρ.le
    have hXR : ∀ l, ‖(X * R).coeff l‖ * ρ ^ l ≤ ρ ^ (j + 1) := by
      intro l
      cases l with
      | zero => simp; positivity
      | succ l =>
        rw [coeff_X_mul, pow_succ, pow_succ, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (ihR l) hρ.le
    refine ⟨fun l => ?_, fun l => ?_⟩
    · rw [monomialDivQuotRem_succ]
      simp only
      rw [coeff_sub, coeff_C_mul]
      refine (mul_le_mul_of_nonneg_right (complexPadic_norm_sub_le_max p _ _)
        (pow_nonneg hρ.le l)).trans ?_
      rw [max_mul_of_nonneg _ _ (pow_nonneg hρ.le l)]
      refine max_le (hXR l) ?_
      rw [norm_mul, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hW l) (norm_nonneg _)).trans hr
    · rw [monomialDivQuotRem_succ]
      simp only
      rw [coeff_add, coeff_C]
      cases l with
      | zero =>
        simp only [mul_coeff_zero, coeff_X_zero, zero_mul, zero_add, pow_zero,
          mul_one]
        calc ‖r‖ ≤ ‖r‖ * ((p : ℝ) * ρ ^ N) := le_mul_of_one_le_right (norm_nonneg _) hK
          _ = (p : ℝ) * (‖r‖ * ρ ^ N) := by ring
          _ ≤ (p : ℝ) * ρ ^ (j + 1) := mul_le_mul_of_nonneg_left hr hp0
      | succ l =>
        rw [coeff_X_mul, if_neg (Nat.succ_ne_zero l), add_zero, pow_succ, pow_succ, ← mul_assoc,
          ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (ihQ l) hρ.le

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.E
