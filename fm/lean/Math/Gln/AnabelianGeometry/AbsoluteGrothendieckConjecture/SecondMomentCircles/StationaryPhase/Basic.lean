import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.StationaryPhase

namespace AbsoluteGrothendieck.SecondMomentDistributions.StationaryPhase
noncomputable section
open Finset
variable {p : ℕ} [hp : Fact p.Prime]

theorem prime_real_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos

theorem one_lt_prime_cast_real₄ : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt

theorem Pn_positive (k : ℕ) : 0 < InvPrimePow₂ p k := zpow_pos prime_real_pos _

theorem Pn_antitone_of_le {k m : ℕ} (h : k ≤ m) : InvPrimePow₂ p m ≤ InvPrimePow₂ p k :=
  zpow_le_zpow_right₀ one_lt_prime_cast_real₄.le (by omega)

theorem Pn_lt_one {k : ℕ} (h : 1 ≤ k) : InvPrimePow₂ p k < 1 :=
  zpow_lt_one_of_neg₀ one_lt_prime_cast_real₄ (by omega)

theorem Pn_add_eq_mul (k m : ℕ) : InvPrimePow₂ p (k + m) = InvPrimePow₂ p k * InvPrimePow₂ p m := by
  unfold InvPrimePow₂
  rw [← zpow_add₀ prime_real_pos.ne']
  congr 1
  push_cast
  ring

theorem Pn_two_mul_sub_two (l : ℕ) (hl : 1 ≤ l) : InvPrimePow₂ p (2 * l - 2) = (p : ℝ) ^ 2 * (InvPrimePow₂ p l * InvPrimePow₂ p l) := by
  unfold InvPrimePow₂
  rw [← zpow_natCast, ← zpow_add₀ prime_real_pos.ne', ← zpow_add₀ prime_real_pos.ne']
  congr 1
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

theorem padicInt_norm_p_pow_eq_invPrimePow (k : ℕ) : ‖(p : ℤ_[p]) ^ k‖ = InvPrimePow₂ p k := PadicInt.norm_p_pow k

theorem norm_ppow_mul (k : ℕ) (x : ℤ_[p]) : ‖(p : ℤ_[p]) ^ k * x‖ ≤ InvPrimePow₂ p k := by
  rw [norm_mul, padicInt_norm_p_pow_eq_invPrimePow]
  exact mul_le_of_le_one_right (Pn_positive k).le (PadicInt.norm_le_one x)

theorem padicInt_norm_add_le_max (x y : ℤ_[p]) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := PadicInt.nonarchimedean x y

theorem norm_eq_one_of_norm_sub_one_lt₃ {y : ℤ_[p]} (h : ‖y - 1‖ < 1) : ‖y‖ = 1 := by
  refine le_antisymm (PadicInt.norm_le_one y) (not_lt.mp fun hlt => ?_)
  have e1 : (1 : ℤ_[p]) = y + -(y - 1) := by ring
  have h2 := padicInt_norm_add_le_max y (-(y - 1))
  rw [← e1, norm_neg, norm_one] at h2
  exact absurd h2 (not_le.mpr (max_lt hlt h))

theorem mem_principalUnits_of_norm_sub_one_le {u : ℤ_[p]} {k : ℕ} (hk : 2 ≤ k) (h : ‖u - 1‖ ≤ InvPrimePow₂ p k) : u ∈ U2 p := by
  have h2 : InvPrimePow₂ p k ≤ InvPrimePow₂ p 2 := Pn_antitone_of_le hk
  show ‖u - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ)
  have h3 : InvPrimePow₂ p 2 = (p : ℝ) ^ (-2 : ℤ) := by simp [InvPrimePow₂]
  linarith

theorem one_add_mem_U2 {A : ℤ_[p]} {k : ℕ} (hk : 2 ≤ k) (h : ‖A‖ ≤ InvPrimePow₂ p k) : 1 + A ∈ U2 p :=
  mem_principalUnits_of_norm_sub_one_le hk (by rw [add_sub_cancel_left]; exact h)

section E
variable {e : ℚ_[p] → ℂ_[p]}

theorem addChar_eq_one_of_norm_le_one (he : IsAddCharWithIntegerKernel p e) {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) : e x = 1 := (he.2 x).2 hx

theorem e_ne_one (he : IsAddCharWithIntegerKernel p e) {x : ℚ_[p]} (hx : 1 < ‖x‖) : e x ≠ 1 :=
  fun h => absurd ((he.2 x).1 h) (not_le.mpr hx)

theorem addCharIntegerKernel_add (he : IsAddCharWithIntegerKernel p e) (x y : ℚ_[p]) : e (x + y) = e x * e y := he.1 x y

theorem addCharIntegerKernel_zero (he : IsAddCharWithIntegerKernel p e) : e 0 = 1 := addChar_eq_one_of_norm_le_one he (by simp)

theorem addCharIntegerKernel_natCast_mul (he : IsAddCharWithIntegerKernel p e) (x : ℚ_[p]) (k : ℕ) : e ((k : ℚ_[p]) * x) = e x ^ k := by
  induction k with
  | zero => simp [addCharIntegerKernel_zero he]
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, addCharIntegerKernel_add he, ih, pow_succ]

theorem addCharIntegerKernel_sum (he : IsAddCharWithIntegerKernel p e) {ι : Type} (s : Finset ι) (f : ι → ℚ_[p]) :
    e (∑ i ∈ s, f i) = ∏ i ∈ s, e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [addCharIntegerKernel_zero he]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, addCharIntegerKernel_add he, ih]

theorem norm_addCharIntegerKernel (he : IsAddCharWithIntegerKernel p e) (x : ℚ_[p]) : ‖e x‖ = 1 := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖x‖ (one_lt_prime_cast_real₄ (p := p))
  have h1 : e (((p ^ k : ℕ) : ℚ_[p]) * x) = 1 := by
    apply addChar_eq_one_of_norm_le_one he
    rw [norm_mul, Nat.cast_pow, Padic.norm_p_pow, zpow_neg, zpow_natCast,
      inv_mul_le_iff₀ (pow_pos prime_real_pos k), mul_one]
    exact hk.le
  rw [addCharIntegerKernel_natCast_mul he] at h1
  have h2 := congrArg norm h1
  rw [norm_pow, norm_one] at h2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero k hp.out.ne_zero)).1 h2

theorem norm_div_ppow (x : ℤ_[p]) (M : ℕ) :
    ‖(x : ℚ_[p]) / (p : ℚ_[p]) ^ M‖ = ‖x‖ / InvPrimePow₂ p M := by
  rw [norm_div, PadicInt.padic_norm_e_of_padicInt, Padic.norm_p_pow]

theorem addChar_div_pow_eq_one (he : IsAddCharWithIntegerKernel p e) {M : ℕ} {x : ℤ_[p]} (h : ‖x‖ ≤ InvPrimePow₂ p M) :
    e ((x : ℚ_[p]) / (p : ℚ_[p]) ^ M) = 1 := by
  apply addChar_eq_one_of_norm_le_one he
  rw [norm_div_ppow]
  exact div_le_one_of_le₀ h (Pn_positive M).le

theorem addChar_div_pow_mul (he : IsAddCharWithIntegerKernel p e) (M : ℕ) (x y : ℤ_[p]) :
    e ((x : ℚ_[p]) / (p : ℚ_[p]) ^ M) * e ((y : ℚ_[p]) / (p : ℚ_[p]) ^ M) =
      e (((x + y : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ M) := by
  rw [← addCharIntegerKernel_add he]
  congr 1
  push_cast
  ring

theorem addChar_div_pow_congr (he : IsAddCharWithIntegerKernel p e) {M : ℕ} {x y : ℤ_[p]} (h : ‖x - y‖ ≤ InvPrimePow₂ p M) :
    e ((x : ℚ_[p]) / (p : ℚ_[p]) ^ M) = e ((y : ℚ_[p]) / (p : ℚ_[p]) ^ M) := by
  have hx : x = y + (x - y) := by ring
  conv_lhs => rw [hx]
  rw [← addChar_div_pow_mul he, addChar_div_pow_eq_one he h, mul_one]

end E

section Lg
variable {lg : ℤ_[p] → ℤ_[p]}

theorem lg_one_eq_zero_of_map_mul (hmul : ∀ u ∈ U2 p, ∀ v ∈ U2 p, lg (u * v) = lg u + lg v) : lg 1 = 0 := by
  have h1 : (1 : ℤ_[p]) ∈ U2 p := by
    show ‖(1 : ℤ_[p]) - 1‖ ≤ _
    rw [sub_self, norm_zero]
    exact (zpow_pos prime_real_pos _).le
  have := hmul 1 h1 1 h1
  rw [one_mul] at this
  simpa using this

theorem norm_log_add_log_sub_log_le (hmul : ∀ u ∈ U2 p, ∀ v ∈ U2 p, lg (u * v) = lg u + lg v)
    (hnorm : ∀ u ∈ U2 p, ‖lg u‖ = (p : ℝ) ^ 2 * ‖u - 1‖) {l : ℕ} (hl : 2 ≤ l) {A B : ℤ_[p]}
    (hA : ‖A‖ ≤ InvPrimePow₂ p l) (hB : ‖B‖ ≤ InvPrimePow₂ p l) :
    ‖(lg (1 + A) + lg (1 + B)) - lg (1 + A + B)‖ ≤ InvPrimePow₂ p (2 * l - 2) := by
  have hAB : ‖A + B‖ ≤ InvPrimePow₂ p l := (padicInt_norm_add_le_max A B).trans (max_le hA hB)
  have hu : ‖1 + A + B‖ = 1 := by
    apply norm_eq_one_of_norm_sub_one_lt₃
    rw [show 1 + A + B - 1 = A + B by ring]
    exact hAB.trans_lt (Pn_lt_one (by omega))
  have hinv : (1 + A + B) * (1 + A + B).inv = 1 := PadicInt.mul_inv hu
  set w := (1 + A + B).inv with hw
  have key : (1 + A) * (1 + B) = (1 + A + B) * (1 + A * B * w) := by
    linear_combination (-(A * B)) * hinv
  have hABw : ‖A * B * w‖ ≤ InvPrimePow₂ p l * InvPrimePow₂ p l := by
    rw [norm_mul, norm_mul]
    calc ‖A‖ * ‖B‖ * ‖w‖ ≤ ‖A‖ * ‖B‖ * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one w) (by positivity)
      _ = ‖A‖ * ‖B‖ := mul_one _
      _ ≤ InvPrimePow₂ p l * InvPrimePow₂ p l := mul_le_mul hA hB (norm_nonneg _) (Pn_positive l).le
  have hABw2 : ‖A * B * w‖ ≤ InvPrimePow₂ p 2 := by
    refine hABw.trans ?_
    rw [← Pn_add_eq_mul]
    exact Pn_antitone_of_le (by omega)
  have m1 := one_add_mem_U2 hl hA
  have m2 := one_add_mem_U2 hl hB
  have m3 : 1 + A + B ∈ U2 p := by
    rw [add_assoc]; exact one_add_mem_U2 hl hAB
  have m4 := one_add_mem_U2 (le_refl 2) hABw2
  have h1 := hmul (1 + A) m1 (1 + B) m2
  rw [key, hmul (1 + A + B) m3 (1 + A * B * w) m4] at h1
  rw [← h1, add_sub_cancel_left, hnorm _ m4, add_sub_cancel_left, Pn_two_mul_sub_two l (by omega)]
  exact mul_le_mul_of_nonneg_left hABw (by positivity)

end Lg

end
end AbsoluteGrothendieck.SecondMomentDistributions.StationaryPhase
