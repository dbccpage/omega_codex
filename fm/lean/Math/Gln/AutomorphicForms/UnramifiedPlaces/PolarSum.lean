import Gln.GaussianModel.TensorProducts.IntersectionNumbers.Sums

noncomputable section
namespace UnramifiedPlaces
open GaussianTensorProducts.Number Real Finset MeasureTheory ComplexConjugate

variable {Λ : Type} [Fintype Λ] {l : Λ → ℂ} {A B χ : ℝ → ℝ} {α β r t : ℝ} {q : ℕ}

theorem polar_const_mul (q : ℕ) (l : Λ → ℂ) (c : ℝ) (A B : ℝ → ℝ) :
    polar q l (fun s => c * A s) (fun s => c * B s) = (c ^ 2 : ℝ) * polar q l A B := by
  have e (x : ℝ) : overlap (fun σ => exp (σ / 2) * (c * A σ)) (fun σ => exp (σ / 2) * (c * B σ)) x =
      c ^ 2 * overlap (fun σ => exp (σ / 2) * A σ) (fun σ => exp (σ / 2) * B σ) x := by
    rw [overlap, overlap, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    dsimp only
    ring
  rw [polar, polar, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [e, Complex.ofReal_mul]
  ring

theorem polar_eq_single (a : Around r α A) (b : Around r β B) (short : 2 * r < log q) {j : ℤ} (e : α - β = j * log q) :
    polar q l A B = (∑ a, l a ^ j) * overlap (fun σ => exp (σ / 2) * A σ) (fun σ => exp (σ / 2) * B σ) (α - β) := by
  rw [e]
  refine tsum_eq_single j fun k ne => ?_
  have z := log_natCast_nonneg q
  have far : 2 * r < |α - β - k * log q| := by
    rw [e]
    obtain lt | lt := ne.lt_or_gt
    · have : (k + 1 : ℝ) ≤ j := mod_cast lt
      exact lt_abs.2 (.inl (by nlinarith))
    · have : (j + 1 : ℝ) ≤ k := mod_cast lt
      exact lt_abs.2 (.inr (by nlinarith))
  rw [overlap_eq_zero (a.mul _) (b.mul _) far, Complex.ofReal_zero, mul_zero]

def tilted (χ : ℝ → ℝ) (t s : ℝ) : ℝ := (1 + exp (-s)) * χ (s - t)

def centred (χ : ℝ → ℝ) (t u : ℝ) : ℝ := (exp (u / 2) + exp (-t) * exp (-(u / 2))) * χ u

def pairing (χ : ℝ → ℝ) (t t' : ℝ) : ℝ := ∫ u, centred χ t u * centred χ t' u

theorem around_tilted (ar : Around r 0 χ) (t : ℝ) : Around r t (tilted χ t) := (ar.shift t).mul fun s => 1 + exp (-s)

theorem exp_mul_tilted (χ : ℝ → ℝ) (t s : ℝ) : exp (s / 2) * tilted χ t s = exp (t / 2) * centred χ t (s - t) := by
  have x : exp (t / 2) * exp ((s - t) / 2) = exp (s / 2) := by
    rw [← exp_add]; congr 1; ring
  have y : exp (t / 2) * (exp (-t) * exp (-((s - t) / 2))) = exp (s / 2) * exp (-s) := by
    rw [← exp_add, ← exp_add, ← exp_add]; congr 1; ring
  unfold tilted centred
  linear_combination -χ (s - t) * (x + y)

theorem overlap_tilted (χ : ℝ → ℝ) (t t' : ℝ) :
    overlap (fun σ => exp (σ / 2) * tilted χ t σ) (fun σ => exp (σ / 2) * tilted χ t' σ) (t - t') = exp (t / 2) * exp (t' / 2) * pairing χ t t' := by
  rw [overlap, pairing, ← integral_sub_right_eq_self (fun u => centred χ t u * centred χ t' u) t, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [exp_mul_tilted, exp_mul_tilted, show σ - (t - t') - t' = σ - t by ring]
  ring

theorem polar_tilted_self (ar : Around r 0 χ) (short : 2 * r < log q) (t : ℝ) :
    polar q l (tilted χ t) (tilted χ t) = (Fintype.card Λ * (exp (t / 2) * exp (t / 2) * pairing χ t t) : ℝ) := by
  rw [polar_eq_single (j := 0) (around_tilted ar t) (around_tilted ar t) short (by simp), overlap_tilted, Complex.ofReal_mul (Fintype.card Λ)]
  congr 1
  simp

theorem polar_tilted_zero (ar : Around r 0 χ) (short : 2 * r < log q) (j : ℕ) :
    polar q l (tilted χ (j * log q)) (tilted χ 0) = (∑ a, l a ^ j) * (exp (j * log q / 2) * pairing χ (j * log q) 0 : ℝ) := by
  rw [polar_eq_single (j := j) (around_tilted ar _) (around_tilted ar _) short (by simp), overlap_tilted]
  simp only [zpow_natCast, zero_div, exp_zero, mul_one]

theorem centred_nonneg (nonneg : ∀ s, 0 ≤ χ s) (t u : ℝ) : 0 ≤ centred χ t u := mul_nonneg (by positivity) (nonneg u)

theorem centred_le (nonneg : ∀ s, 0 ≤ χ s) (z : 0 ≤ t) (u : ℝ) : centred χ t u ≤ centred χ 0 u := by
  have : exp (-t) ≤ exp (-0) := exp_le_exp.2 (neg_le_neg z)
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right this (exp_nonneg _))) (nonneg u)

theorem centred_zero_le (nonneg : ∀ s, 0 ≤ χ s) (ar : Around r 0 χ) (short : r ≤ log 2) (t u : ℝ) : centred χ 0 u ≤ 3 * centred χ t u := by
  unfold centred
  obtain z | ne := eq_or_ne (χ u) 0
  · simp [z]
  have near : -u ≤ log 2 := by
    have := (abs_le.1 (ar u ne)).1
    linarith
  have two : exp (-u) ≤ 2 := (le_log_iff_exp_le two_pos).1 near
  have e : exp (-(u / 2)) = exp (-u) * exp (u / 2) := by
    rw [← exp_add]; congr 1; ring
  have x : exp (-(u / 2)) ≤ 2 * exp (u / 2) := e.trans_le (mul_le_mul_of_nonneg_right two (exp_nonneg _))
  have y : 0 ≤ exp (-t) * exp (-(u / 2)) := by positivity
  rw [← mul_assoc, neg_zero, exp_zero, one_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (nonneg u)

theorem continuous_centred (cont : Continuous χ) (t : ℝ) : Continuous (centred χ t) := by
  unfold centred
  fun_prop

theorem compact_centred (ar : Around r 0 χ) (t t' : ℝ) : HasCompactSupport fun u => centred χ t u * centred χ t' u :=
  ((ar.mul fun u => exp (u / 2) + exp (-t') * exp (-(u / 2))).mul (centred χ t)).compact

theorem integrable_centred (cont : Continuous χ) (ar : Around r 0 χ) (t t' : ℝ) : Integrable fun u => centred χ t u * centred χ t' u :=
  ((continuous_centred cont t).mul (continuous_centred cont t')).integrable_of_hasCompactSupport (compact_centred ar t t')

theorem pairing_pos (cont : Continuous χ) (ne : χ ≠ 0) (ar : Around r 0 χ) : 0 < pairing χ 0 0 := by
  obtain ⟨u, ne⟩ := Function.ne_iff.1 ne
  have z : centred χ 0 u ≠ 0 := mul_ne_zero (by positivity) ne
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := u) ((continuous_centred cont 0).mul (continuous_centred cont 0))
    (compact_centred ar 0 0) (fun u => mul_self_nonneg _) (mul_ne_zero z z)

theorem pairing_self_le (cont : Continuous χ) (nonneg : ∀ s, 0 ≤ χ s) (ar : Around r 0 χ) (z : 0 ≤ t) : pairing χ t t ≤ pairing χ 0 0 :=
  integral_mono (integrable_centred cont ar t t) (integrable_centred cont ar 0 0) fun u =>
    mul_self_le_mul_self (centred_nonneg nonneg t u) (centred_le nonneg z u)

theorem pairing_zero_le (cont : Continuous χ) (nonneg : ∀ s, 0 ≤ χ s) (ar : Around r 0 χ) (short : r ≤ log 2) (t : ℝ) :
    pairing χ 0 0 ≤ 3 * pairing χ t 0 := by
  rw [pairing, pairing, ← integral_const_mul]
  refine integral_mono (integrable_centred cont ar 0 0) ((integrable_centred cont ar t 0).const_mul 3) fun u => ?_
  dsimp only
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (centred_zero_le nonneg ar short t u) (centred_nonneg nonneg 0 u)

theorem le_of_bracket {n L : ℝ} (cont : Continuous χ) (nonneg : ∀ s, 0 ≤ χ s) (ne : χ ≠ 0) (ar : Around r 0 χ) (short : r ≤ log 2) (z : 0 ≤ t)
    (zn : 0 ≤ n) (zL : 0 ≤ L) (h : 0 ≤ n * pairing χ t t + n * pairing χ 0 0 - 2 * L * pairing χ t 0) : L ≤ 3 * n := by
  have x := mul_le_mul_of_nonneg_left (pairing_self_le cont nonneg ar z) zn
  have y := mul_le_mul_of_nonneg_left (pairing_zero_le cont nonneg ar short t) zL
  exact le_of_mul_le_mul_right (by linarith) (pairing_pos cont ne ar)

theorem norm_powerSum_le {q j : ℕ} {ρ : ℝ} {χ : ℝ → ℝ} (two : 2 ≤ q) (r' : ρ ≤ 1 / 10) (cont : Continuous χ) (nonneg : ∀ s, 0 ≤ χ s) (ne : χ ≠ 0)
    (ar : Around (ρ / 2) 0 χ)
    (gram : ∀ a b : ℂ, ‖a‖ ≤ 1 / 2 → ‖b‖ ≤ 1 / 2 → 0 ≤ ‖a‖ ^ 2 * (polar q l (tilted χ (j * log q)) (tilted χ (j * log q))).re +
      ‖b‖ ^ 2 * (polar q l (tilted χ 0) (tilted χ 0)).re + 2 * (conj a * b * polar q l (tilted χ (j * log q)) (tilted χ 0)).re) :
    ‖∑ a, l a ^ j‖ ≤ 3 * Fintype.card Λ := by
  have lq : log 2 ≤ log q := log_le_log two_pos (mod_cast two)
  have l2 : 1 / 2 ≤ log 2 := by
    have := one_sub_inv_le_log_of_pos (x := 2) two_pos
    linarith
  have short : 2 * (ρ / 2) < log q := by linarith
  have z : (0 : ℝ) ≤ j * log q := mul_nonneg (Nat.cast_nonneg j) (by linarith)
  rw [polar_tilted_self ar short, polar_tilted_self ar short, polar_tilted_zero ar short] at gram
  refine le_of_bracket cont nonneg ne ar (by linarith) z (Nat.cast_nonneg _) (norm_nonneg _) ?_
  generalize (j * log q : ℝ) = t at gram z ⊢
  obtain ⟨ε, one, e⟩ := Complex.exists_norm_eq_mul_self (∑ a, l a ^ j)
  have inv : exp (-(t / 2)) * exp (t / 2) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have inv' : ((exp (-(t / 2)) : ℝ) : ℂ) * (exp (t / 2) : ℝ) = 1 := by rw [← Complex.ofReal_mul, inv, Complex.ofReal_one]
  have na : ‖((exp (-(t / 2)) / 2 : ℝ) : ℂ)‖ = exp (-(t / 2)) / 2 := by
    rw [Complex.norm_real, norm_of_nonneg (by positivity)]
  have nb : ‖-ε / 2‖ = 1 / 2 := by rw [norm_div, norm_neg, one, Complex.norm_ofNat]
  have le : exp (-(t / 2)) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have cross : conj ((exp (-(t / 2)) / 2 : ℝ) : ℂ) * (-ε / 2) * ((∑ a, l a ^ j) * (exp (t / 2) * pairing χ t 0 : ℝ)) =
      (-(‖∑ a, l a ^ j‖ * pairing χ t 0 / 4) : ℝ) := by
    rw [Complex.conj_ofReal]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]
    rw [e]
    linear_combination -(ε * (∑ a, l a ^ j) * (pairing χ t 0 : ℝ) / 4) * inv'
  have key := gram (exp (-(t / 2)) / 2 : ℝ) (-ε / 2) (na.trans_le (by linarith)) nb.le
  rw [cross, na, nb, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re, zero_div, exp_zero] at key
  have sq : (exp (-(t / 2)) / 2) ^ 2 * (Fintype.card Λ * (exp (t / 2) * exp (t / 2) * pairing χ t t)) = Fintype.card Λ * pairing χ t t / 4 := by
    linear_combination (Fintype.card Λ * pairing χ t t / 4 * (exp (-(t / 2)) * exp (t / 2) + 1)) * inv
  rw [sq] at key
  linarith

end UnramifiedPlaces
