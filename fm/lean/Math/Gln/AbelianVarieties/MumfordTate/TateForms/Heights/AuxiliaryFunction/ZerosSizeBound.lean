import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.AuxiliaryFunction.ZerosCongruence

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem exp_neg_two_lt_half : Real.exp (-2) < 1 / 2 := by
  have h1 : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; simp
  have h2 := Real.add_one_le_exp (2 : ℝ)
  nlinarith [Real.exp_pos (-2)]

theorem exp_mul_gaussian_mul_pow_lt_half {C₁ c₂ C₂ A₁ Q L : ℝ} {k m : ℕ} (hC₁ : 0 ≤ C₁) (hc₂ : 0 < c₂) (hC₂ : 1 ≤ C₂)
    (hQ : 1 ≤ Q) (hL : 1 ≤ L) (hLA : L ≤ A₁ * Q)
    (norms_le_uniformBound : (((m : ℝ) + 1) * (C₁ + k) * A₁ + C₂ + 1) / c₂ < Q) :
    Real.exp (C₁ * Q ^ 3 * L) * (C₂ * Real.exp L ^ k * Real.exp (-c₂ * (Q ^ 3) ^ 2)) *
      (Real.exp (C₁ * Q ^ 3 * L) * Real.exp L ^ k) ^ m < 1 / 2 := by
  have hQ0 : 0 < Q := by linarith
  have hA : 0 ≤ A₁ := by
    by_contra h; push_neg at h; nlinarith
  have eL : Real.exp L ^ k = Real.exp (k * L) := (Real.exp_nat_mul L k).symm
  have eP : (Real.exp (C₁ * Q ^ 3 * L) * Real.exp L ^ k) ^ m =
      Real.exp (m * (C₁ * Q ^ 3 * L + k * L)) := by
    rw [eL, ← Real.exp_add, ← Real.exp_nat_mul]
  rw [eP, eL]
  have eq : Real.exp (C₁ * Q ^ 3 * L) * (C₂ * Real.exp (k * L) * Real.exp (-c₂ * (Q ^ 3) ^ 2)) *
      Real.exp (m * (C₁ * Q ^ 3 * L + k * L)) =
      C₂ * Real.exp (((m : ℝ) + 1) * (C₁ * Q ^ 3 * L + k * L) - c₂ * Q ^ 2 * Q ^ 4) := by
    rw [show ((m : ℝ) + 1) * (C₁ * Q ^ 3 * L + k * L) - c₂ * Q ^ 2 * Q ^ 4 =
      C₁ * Q ^ 3 * L + k * L + -c₂ * (Q ^ 3) ^ 2 + m * (C₁ * Q ^ 3 * L + k * L) by ring]
    rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
  rw [eq]
  have hQ4 : 1 ≤ Q ^ 4 := one_le_pow₀ hQ
  have hQQ4 : Q ≤ Q ^ 4 := by simpa using pow_le_pow_right₀ hQ (show 1 ≤ 4 by norm_num)
  have hQ2 : Q ≤ Q ^ 2 := by simpa using pow_le_pow_right₀ hQ (show 1 ≤ 2 by norm_num)
  have hZb : C₁ * Q ^ 3 * L + k * L ≤ (C₁ + k) * A₁ * Q ^ 4 := by
    have h1 : C₁ * Q ^ 3 * L ≤ C₁ * Q ^ 3 * (A₁ * Q) := mul_le_mul_of_nonneg_left hLA (by positivity)
    have h2 : (k : ℝ) * L ≤ k * (A₁ * Q) := mul_le_mul_of_nonneg_left hLA (by positivity)
    have h3 : A₁ * Q ≤ A₁ * Q ^ 4 := mul_le_mul_of_nonneg_left hQQ4 hA
    have h4 : (k : ℝ) * (A₁ * Q) ≤ k * (A₁ * Q ^ 4) := mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith
  have hcQ : ((m : ℝ) + 1) * (C₁ + k) * A₁ + C₂ + 1 < c₂ * Q := by
    have := (div_lt_iff₀ hc₂).1 norms_le_uniformBound; linarith
  have hW : ((m : ℝ) + 1) * (C₁ * Q ^ 3 * L + k * L) - c₂ * Q ^ 2 * Q ^ 4 ≤ -(C₂ + 1) := by
    have h5 : ((m : ℝ) + 1) * (C₁ * Q ^ 3 * L + k * L) ≤ ((m : ℝ) + 1) * ((C₁ + k) * A₁ * Q ^ 4) :=
      mul_le_mul_of_nonneg_left hZb (by positivity)
    have h6 : c₂ * Q ≤ c₂ * Q ^ 2 := mul_le_mul_of_nonneg_left hQ2 hc₂.le
    have h7 : (((m : ℝ) + 1) * (C₁ + k) * A₁ + C₂ + 1) * Q ^ 4 ≤ c₂ * Q ^ 2 * Q ^ 4 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h8 : (C₂ + 1) ≤ (C₂ + 1) * Q ^ 4 := by nlinarith
    nlinarith
  have hC₂e : C₂ ≤ Real.exp (C₂ - 1) := by have := Real.add_one_le_exp (C₂ - 1); linarith
  calc C₂ * Real.exp (((m : ℝ) + 1) * (C₁ * Q ^ 3 * L + k * L) - c₂ * Q ^ 2 * Q ^ 4)
      ≤ Real.exp (C₂ - 1) * Real.exp (-(C₂ + 1)) :=
        mul_le_mul hC₂e (Real.exp_le_exp.2 hW) (by positivity) (by positivity)
    _ = Real.exp (-2) := by rw [← Real.exp_add]; ring_nf
    _ < 1 / 2 := exp_neg_two_lt_half

theorem exp_pow_mul_exp_neg_pow_mul_lt_half {C₁ A₁ Q L : ℝ} {k m E a : ℕ} (hC₁ : 0 ≤ C₁) (hQ : 1 ≤ Q) (hL : 1 ≤ L)
    (hLA : L ≤ A₁ * Q) (ha : 5 ≤ a) (hE : (E : ℝ) ≤ 5 * k * Q ^ 2)
    (norms_le_uniformBound : 5 * (k : ℝ) * A₁ + k * A₁ + m * (C₁ + k) * A₁ + 2 ≤ Q) :
    Real.exp L ^ E * Real.exp (-Q ^ a) * Real.exp L ^ k *
      (Real.exp (C₁ * Q ^ 3 * L) * Real.exp L ^ k) ^ m < 1 / 2 := by
  have hQ0 : 0 < Q := by linarith
  have hA : 0 ≤ A₁ := by
    by_contra h; push_neg at h; nlinarith
  have eE : Real.exp L ^ E = Real.exp (E * L) := (Real.exp_nat_mul L E).symm
  have eL : Real.exp L ^ k = Real.exp (k * L) := (Real.exp_nat_mul L k).symm
  have eP : (Real.exp (C₁ * Q ^ 3 * L) * Real.exp L ^ k) ^ m =
      Real.exp (m * (C₁ * Q ^ 3 * L + k * L)) := by
    rw [eL, ← Real.exp_add, ← Real.exp_nat_mul]
  rw [eP, eE, eL, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  have hQ4 : 1 ≤ Q ^ 4 := one_le_pow₀ hQ
  have hQQ4 : Q ≤ Q ^ 4 := by simpa using pow_le_pow_right₀ hQ (show 1 ≤ 4 by norm_num)
  have hQ5 : Q ^ 5 ≤ Q ^ a := pow_le_pow_right₀ hQ ha
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have h1 : (E : ℝ) * L ≤ 5 * k * Q ^ 2 * (A₁ * Q) :=
    mul_le_mul hE hLA (by linarith) (by positivity)
  have h1' : 5 * (k : ℝ) * Q ^ 2 * (A₁ * Q) ≤ 5 * k * A₁ * Q ^ 4 := by
    have : Q ^ 3 ≤ Q ^ 4 := pow_le_pow_right₀ hQ (by norm_num)
    have e : 5 * (k : ℝ) * Q ^ 2 * (A₁ * Q) = 5 * k * A₁ * Q ^ 3 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left this (by positivity)
  have h2 : C₁ * Q ^ 3 * L ≤ C₁ * A₁ * Q ^ 4 := by
    have := mul_le_mul_of_nonneg_left hLA (show 0 ≤ C₁ * Q ^ 3 by positivity)
    nlinarith
  have h3 : (k : ℝ) * L ≤ k * A₁ * Q ^ 4 := by
    have := mul_le_mul_of_nonneg_left hLA (show (0 : ℝ) ≤ k by positivity)
    have h' : (k : ℝ) * (A₁ * Q) ≤ k * (A₁ * Q ^ 4) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQQ4 hA) (by positivity)
    nlinarith
  have h4 : (m : ℝ) * (C₁ * Q ^ 3 * L + k * L) ≤ m * ((C₁ + k) * A₁ * Q ^ 4) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have h5 : (5 * (k : ℝ) * A₁ + k * A₁ + m * (C₁ + k) * A₁ + 2) * Q ^ 4 ≤ Q * Q ^ 4 :=
    mul_le_mul_of_nonneg_right norms_le_uniformBound (by positivity)
  have h6 : Q * Q ^ 4 = Q ^ 5 := by ring
  have hX : (E : ℝ) * L + -Q ^ a + k * L + m * (C₁ * Q ^ 3 * L + k * L) ≤ -2 := by nlinarith
  calc Real.exp ((E : ℝ) * L + -Q ^ a + k * L + m * (C₁ * Q ^ 3 * L + k * L))
      ≤ Real.exp (-2) := Real.exp_le_exp.2 hX
    _ < 1 / 2 := exp_neg_two_lt_half

theorem abs_tensorAction_le_mul_entrySumNorm_pow {J : Type} [Fintype J] [DecidableEq J] {w : Ten ℚ J (g + g)}
    {γ' : Mat ℚ (g + g)} {ψ' : Ten ℤ J (g + g)} (hψ' : ev w γ' = fun i => (ψ' i : ℚ))
    (b : Mat ℤ (g + g)) {K0 : Mat ℝ (g + g)} (hK : qr γ' * b.map (Int.cast : ℤ → ℝ) = K0)
    {Q : ℝ} (hw : ∀ i, |(w i : ℝ)| ≤ Q) (hQ : 0 ≤ Q) (i : J → Fin (g + g)) :
    |((ev ψ' b i : ℤ) : ℝ)| ≤ Q * nm K0 ^ Fintype.card J := by
  have a1 := congrFun (ev_map (Int.castRingHom ℝ) ψ' b) i
  have a2 := ev_map (Rat.castHom ℝ) w γ'
  rw [hψ'] at a2
  have a3 : (fun i => (ψ' i : ℝ)) = ev (fun i => (w i : ℝ)) (qr γ') := by
    simpa [qr] using a2
  have e1 : ((ev ψ' b i : ℤ) : ℝ) = ev (fun i => (w i : ℝ)) K0 i := by
    have a1' : ((ev ψ' b i : ℤ) : ℝ) = ev (fun i => (ψ' i : ℝ)) (b.map (Int.cast : ℤ → ℝ)) i := by
      simpa using a1
    rw [a1', a3, ev_mul, hK]
  rw [e1, ← Real.norm_eq_abs]
  refine (norm_le_pi_norm (ev (fun i => (w i : ℝ)) K0) i).trans ((norm_ev_le _ _).trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (matrixNorm_nonneg₅ _) _)
  refine (pi_norm_le_iff_of_nonneg hQ).2 fun i => ?_
  rw [Real.norm_eq_abs]; exact hw i

end MumfordTateTateForms
