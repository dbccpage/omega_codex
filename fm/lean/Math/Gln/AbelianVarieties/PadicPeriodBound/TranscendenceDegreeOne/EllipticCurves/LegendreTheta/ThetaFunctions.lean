import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.JacobiTheta.Inversion
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.JacobiTheta.LocalInverse
import Gln.AbelianVarieties.MumfordTate.TateForms.AutomorphicForms.ModularLambda.ThetaExpansion

open Complex
open scoped Real
noncomputable section
namespace MumfordTateTateForms.LG

def thA : Fin 4 → ℂ := ![1 / 2, 0, 1 / 2, 0]
def thB : Fin 4 → ℂ := ![1 / 2, 0, 0, 1 / 2]
def tH (τ : ℂ) (i : Fin 4) (k : ℕ) (u : ℂ) : ℂ := ThetaCharDeriv k (thA i) (u + thB i) τ
def IsThetaFunctionSequence (F : ℕ → ℂ → ℂ) : Prop := ∀ k u, HasDerivAt (F k) (F (k + 1) u) u
def thD (τ a : ℂ) (k : ℕ) (u : ℂ) : ℂ := 2 ^ k * ThetaCharDeriv k a (2 * u) (2 * τ)
variable {τ : ℂ} {F G A B : ℕ → ℂ → ℂ}

theorem deriv_eq_of_hasDerivAt_of_eq {f g f' g' : ℂ → ℂ} (hf : ∀ v, HasDerivAt f (f' v) v) (hg : ∀ v, HasDerivAt g (g' v) v) (e : ∀ v, f v = g v) (v) :
    f' v = g' v := (hf v).unique ((funext e : f = g) ▸ hg v)
theorem IsThetaFunctionSequence.diff (h : IsThetaFunctionSequence F) (k) : Differentiable ℂ (F k) := fun u => (h k u).differentiableAt
theorem IsThetaFunctionSequence.der (h : IsThetaFunctionSequence F) (k) : deriv (F k) = F (k + 1) := funext fun u => (h k u).deriv
theorem jacobiTheta_derivative_chain (h : 0 < τ.im) (i) : IsThetaFunctionSequence (tH τ i) := fun _ u => (hasDerivAt_thetaDeriv_succ h).comp_add_const u _
theorem doubledTheta_derivative_chain (h : 0 < τ.im) (a) : IsThetaFunctionSequence (thD τ a) := fun k u => by
  have := ((hasDerivAt_thetaDeriv_succ (k := k) (a := a) (u := 2 * u) (τ := 2 * τ) (by simpa using h)).comp u ((hasDerivAt_id u).const_mul 2)).const_mul (2 ^ k)
  convert this using 1
  · rfl
  · simp only [thD]; ring
theorem hirota_bilinear_derivatives (hF : IsThetaFunctionSequence F) (hG : IsThetaFunctionSequence G) (hA : IsThetaFunctionSequence A) (hB : IsThetaFunctionSequence B) {u p q w : ℂ}
    (e : ∀ v, F 0 (u + v) * G 0 (u - v) = p * A 0 (v + w) + q * B 0 (v + w)) :
    F 0 u * G 0 u = p * A 0 w + q * B 0 w ∧ F 1 u * G 0 u - F 0 u * G 1 u = p * A 1 w + q * B 1 w ∧
      F 2 u * G 0 u - 2 * F 1 u * G 1 u + F 0 u * G 2 u = p * A 2 w + q * B 2 w := by
  have m := fun k j v => ((hF k (u + v)).comp_const_add u v).fun_mul ((hG j (u - v)).comp_const_sub u v)
  have r := fun k v => (((hA k (v + w)).comp_add_const v w).const_mul p).fun_add (((hB k (v + w)).comp_add_const v w).const_mul q)
  have e1 : ∀ v, F 1 (u + v) * G 0 (u - v) - F 0 (u + v) * G 1 (u - v) = p * A 1 (v + w) + q * B 1 (v + w) := fun v => by
    linear_combination deriv_eq_of_hasDerivAt_of_eq (m 0 0) (r 0) e v
  have e2 := deriv_eq_of_hasDerivAt_of_eq (fun v => (m 1 0 v).fun_sub (m 0 1 v)) (r 1) e1 0
  refine ⟨by simpa using e 0, by simpa using e1 0, ?_⟩
  simp only [add_zero, sub_zero, zero_add, Nat.reduceAdd] at e2
  linear_combination e2

theorem th_half (k u) : ThetaCharDeriv k (1 / 2) (u + 1) τ = -ThetaCharDeriv k (1 / 2) u τ ∧ ThetaCharDeriv k 0 (u + 1) τ = ThetaCharDeriv k 0 u τ ∧
    ThetaCharDeriv k (1 / 2 + 1 / 2) u τ = ThetaCharDeriv k 0 u τ ∧ ThetaCharDeriv k (-(1 / 2)) u τ = ThetaCharDeriv k (1 / 2) u τ := by
  have a := thetaDeriv_add_int (k := k) (a := 1 / 2) (u := u) (τ := τ) 1
  have b := thetaDeriv_add_int (k := k) (a := 0) (u := u) (τ := τ) 1
  have c := thetaCharDeriv_add_intCast (k := k) (a := 0) (u := u) (τ := τ) 1
  have d := thetaCharDeriv_add_intCast (k := k) (a := 1 / 2) (u := u) (τ := τ) (-1)
  rw [show 2 * π * I * (1 / 2) * ((1 : ℤ) : ℂ) = π * I by push_cast; ring, exp_pi_mul_I] at a
  refine ⟨by simpa using a, by simpa using b, ?_, ?_⟩
  · rw [← c]; norm_num
  · rw [← d]; norm_num
theorem jacobiTheta_neg (i k u) : tH τ i k (-u) = ![-1, 1, 1, 1] i * (-1) ^ k * tH τ i k u := by
  have e : -u + 1 / 2 = -(u + 1 / 2) + 1 := by ring
  fin_cases i <;> simp only [tH, thA, thB, Fin.reduceFinMk, Matrix.cons_val, add_zero]
  · rw [e, (th_half _ _).1, thetaCharDeriv_neg, (th_half _ _).2.2.2]; ring
  · rw [thetaCharDeriv_neg, neg_zero]; ring
  · rw [thetaCharDeriv_neg, (th_half _ _).2.2.2]; ring
  · rw [e, (th_half _ _).2.1, thetaCharDeriv_neg, neg_zero]; ring
theorem jacobiTheta_vanishing_at_zero : tH τ 0 0 0 = 0 ∧ tH τ 0 2 0 = 0 ∧ ∀ i : Fin 3, tH τ i.succ 1 0 = 0 := by
  refine ⟨?_, ?_, fun i => ?_⟩
  · have := jacobiTheta_neg (τ := τ) 0 0 0; simp at this; linear_combination this / 2
  · have := jacobiTheta_neg (τ := τ) 0 2 0; simp at this; linear_combination this / 2
  · have := jacobiTheta_neg (τ := τ) i.succ 1 0; fin_cases i <;> simp at this ⊢ <;> linear_combination this / 2
theorem jacobiTheta_product_formula (h : 0 < τ.im) (u v : ℂ) :
    tH τ 1 0 (u + v) * tH τ 1 0 (u - v) = thD τ 0 0 u * thD τ 0 0 v + thD τ (1 / 2) 0 u * thD τ (1 / 2) 0 v ∧
    tH τ 2 0 (u + v) * tH τ 2 0 (u - v) = thD τ (1 / 2) 0 u * thD τ 0 0 v + thD τ 0 0 u * thD τ (1 / 2) 0 v := by
  simp only [tH, thA, thB, thD, Matrix.cons_val, add_zero, pow_zero, one_mul, thetaCharDeriv_zero_addition_formula h, zero_add, (th_half _ _).2.2.1, and_self]
theorem jacobiTheta_add_half (k u) : tH τ 0 k u = tH τ 2 k (u + 1 / 2) ∧ tH τ 3 k u = tH τ 1 k (u + 1 / 2) ∧
    thD τ 0 k (u + 1 / 2) = thD τ 0 k u ∧ thD τ (1 / 2) k (u + 1 / 2) = -thD τ (1 / 2) k u := by
  have e : 2 * (u + 1 / 2) = 2 * u + 1 := by ring
  simp only [tH, thA, thB, thD, Matrix.cons_val, add_zero, e, (th_half _ _).1, (th_half _ _).2.1, mul_neg, and_self]
theorem jacobiTheta_shifted_product_formula (h : 0 < τ.im) (u v : ℂ) :
    tH τ 0 0 (u + v) * tH τ 0 0 (u - v) = -thD τ (1 / 2) 0 u * thD τ 0 0 v + thD τ 0 0 u * thD τ (1 / 2) 0 v ∧
    tH τ 3 0 (u + v) * tH τ 3 0 (u - v) = thD τ 0 0 u * thD τ 0 0 v + -thD τ (1 / 2) 0 u * thD τ (1 / 2) 0 v ∧
    tH τ 0 0 (u + v) * tH τ 2 0 (u - v) = thD τ (1 / 2) 0 (u + 1 / 4) * thD τ 0 0 (v + 1 / 4) + thD τ 0 0 (u + 1 / 4) * thD τ (1 / 2) 0 (v + 1 / 4) ∧
    tH τ 3 0 (u + v) * tH τ 1 0 (u - v) = thD τ 0 0 (u + 1 / 4) * thD τ 0 0 (v + 1 / 4) + thD τ (1 / 2) 0 (u + 1 / 4) * thD τ (1 / 2) 0 (v + 1 / 4) := by
  obtain ⟨a, b⟩ := jacobiTheta_product_formula h (u + 1 / 2) v
  obtain ⟨c, d⟩ := jacobiTheta_product_formula h (u + 1 / 4) (v + 1 / 4)
  rw [(jacobiTheta_add_half _ _).2.2.1, (jacobiTheta_add_half _ _).2.2.2] at a b
  simp only [(jacobiTheta_add_half _ _).1, (jacobiTheta_add_half _ _).2.1, ← a, ← b, ← c, ← d]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 2 <;> ring
theorem jacobiTheta_null_values : tH τ 1 0 0 = MumfordTateTateForms.Q.Le.th3 τ ∧ tH τ 2 0 0 = MumfordTateTateForms.Q.Le.th2 τ ∧ tH τ 3 0 0 = MumfordTateTateForms.Q.Le.thetaFour τ := by
  simp only [tH, thA, thB, Matrix.cons_val, thetaCharDeriv_zero_eq_jacobiTheta, MumfordTateTateForms.Q.Le.th2, MumfordTateTateForms.Q.Le.th3, MumfordTateTateForms.Q.Le.thetaFour]
  refine ⟨by simp, ?_, by simp⟩
  congr 2 <;> ring
theorem jacobiTheta_null_ne_zero (h : 0 < τ.im) : tH τ 1 0 0 ≠ 0 ∧ tH τ 2 0 0 ≠ 0 ∧ tH τ 3 0 0 ≠ 0 := by
  obtain ⟨a, b, c, -⟩ := MumfordTateTateForms.Q.Le.th_ne τ h
  rw [jacobiTheta_null_values.1, jacobiTheta_null_values.2.1, jacobiTheta_null_values.2.2]
  exact ⟨fun e => c (by simp [MumfordTateTateForms.Q.Le.tC, e]), fun e => a (by simp [MumfordTateTateForms.Q.Le.tA, e]), fun e => b (by simp [MumfordTateTateForms.Q.Le.tB, e])⟩

structure LegendreThetaProperties (f : Fin 4 → ℕ → ℂ → ℂ) : Prop where
  r1 : ∀ u, f 0 1 0 ^ 2 * f 1 0 u ^ 2 = f 1 0 0 ^ 2 * (f 0 1 u ^ 2 - f 0 0 u * f 0 2 u) + f 1 0 0 * f 1 2 0 * f 0 0 u ^ 2
  r2 : ∀ u, f 2 0 0 ^ 2 * f 1 0 u ^ 2 - f 1 0 0 ^ 2 * f 2 0 u ^ 2 = f 3 0 0 ^ 2 * f 0 0 u ^ 2
  r3 : ∀ u, f 3 0 0 ^ 2 * f 1 0 u ^ 2 - f 1 0 0 ^ 2 * f 3 0 u ^ 2 = -f 2 0 0 ^ 2 * f 0 0 u ^ 2
  h1 : ∀ u, f 1 0 0 ^ 2 * (f 1 0 u * f 1 2 u - f 1 1 u ^ 2) = f 1 0 0 * f 1 2 0 * f 1 0 u ^ 2 + f 0 1 0 ^ 2 * f 0 0 u ^ 2
  w2 : ∀ u, f 1 0 0 * f 3 0 0 * (f 2 1 u * f 0 0 u - f 2 0 u * f 0 1 u) = -(f 0 1 0 * f 2 0 0) * (f 3 0 u * f 1 0 u)
  jac : f 1 0 0 ^ 4 = f 2 0 0 ^ 4 + f 3 0 0 ^ 4
  q2 : f 2 0 0 ^ 2 * (f 1 0 0 * f 1 2 0) - f 1 0 0 ^ 2 * (f 2 0 0 * f 2 2 0) = f 3 0 0 ^ 2 * f 0 1 0 ^ 2
  q3 : f 3 0 0 ^ 2 * (f 1 0 0 * f 1 2 0) - f 1 0 0 ^ 2 * (f 3 0 0 * f 3 2 0) = -f 2 0 0 ^ 2 * f 0 1 0 ^ 2
  sh : ∀ w, f 0 0 w = 0 → ∀ u, (f 0 0 (u + w) * f 0 2 (u + w) - f 0 1 (u + w) ^ 2) * f 0 0 u ^ 2 =
    (f 0 0 u * f 0 2 u - f 0 1 u ^ 2) * f 0 0 (u + w) ^ 2

theorem jacobiTheta_legendreThetaProperties (h : 0 < τ.im) : LegendreThetaProperties (tH τ) := by
  have c := jacobiTheta_derivative_chain h
  have hA := doubledTheta_derivative_chain h 0
  have hB := doubledTheta_derivative_chain h (1 / 2)
  have key : ∀ i u p q, (∀ v, tH τ i 0 (u + v) * tH τ i 0 (u - v) = p * thD τ 0 0 v + q * thD τ (1 / 2) 0 v) →
      tH τ i 0 u ^ 2 = p * thD τ 0 0 0 + q * thD τ (1 / 2) 0 0 ∧
      tH τ i 0 u * tH τ i 2 u - tH τ i 1 u ^ 2 = (p * thD τ 0 2 0 + q * thD τ (1 / 2) 2 0) / 2 := fun i u p q e => by
    obtain ⟨a, -, b⟩ := hirota_bilinear_derivatives (w := 0) (c i) (c i) hA hB (fun v => by simpa only [add_zero] using e v)
    exact ⟨by linear_combination a, by linear_combination b / 2⟩
  have k0 := fun u => key 0 u _ _ fun v => (jacobiTheta_shifted_product_formula h u v).1
  have k1 := fun u => key 1 u _ _ fun v => (jacobiTheta_product_formula h u v).1
  have k2 := fun u => key 2 u _ _ fun v => (jacobiTheta_product_formula h u v).2
  have k3 := fun u => key 3 u _ _ fun v => (jacobiTheta_shifted_product_formula h u v).2.1
  obtain ⟨z0, -, z⟩ := jacobiTheta_vanishing_at_zero (τ := τ)
  have z1 : tH τ 1 1 0 = 0 := z 0
  have z2 : tH τ 2 1 0 = 0 := z 1
  have z3 : tH τ 3 1 0 = 0 := z 2
  have d0 := (k0 0).2
  have d1 := (k1 0).2
  have d2 := (k2 0).2
  have d3 := (k3 0).2
  rw [z0, zero_mul, zero_sub, neg_eq_iff_eq_neg] at d0
  simp only [z1, z2, z3, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at d1 d2 d3
  have y1 : thD τ 0 1 (1 / 4) = 0 := by
    have : tH (2 * τ) 3 1 0 = 0 := jacobiTheta_vanishing_at_zero.2.2 2
    simp only [tH, thA, thB, Matrix.cons_val] at this
    rw [thD, show (2 : ℂ) * (1 / 4) = 0 + 1 / 2 by ring, this, mul_zero]
  have y2 : thD τ (1 / 2) 0 (1 / 4) = 0 := by
    have : tH (2 * τ) 0 0 0 = 0 := jacobiTheta_vanishing_at_zero.1
    simp only [tH, thA, thB, Matrix.cons_val] at this
    rw [thD, show (2 : ℂ) * (1 / 4) = 0 + 1 / 2 by ring, this, mul_zero]
  have m1 := fun u => (hirota_bilinear_derivatives (c 0) (c 2) hA hB fun v => (jacobiTheta_shifted_product_formula h u v).2.2.1).2.1
  have m2 := fun u => (hirota_bilinear_derivatives (c 3) (c 1) hA hB fun v => (jacobiTheta_shifted_product_formula h u v).2.2.2).1
  simp only [y1, y2, mul_zero, add_zero, zero_add] at m1 m2
  refine ⟨fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_, ?_, ?_, ?_, fun w e u => ?_⟩
  · rw [← neg_sub (tH τ 0 0 u * _), (k0 u).2, d0, d1, (k1 u).1, (k1 0).1, (k0 u).1]; ring
  · simp only [(k0 _).1, (k1 _).1, (k2 _).1, (k3 _).1]; ring
  · simp only [(k0 _).1, (k1 _).1, (k2 _).1, (k3 _).1]; ring
  · rw [(k1 u).2, d0, d1, (k1 u).1, (k1 0).1, (k0 u).1]; ring
  · have a := m1 0
    have b := m2 0
    rw [z0, zero_mul, sub_zero] at a
    rw [zero_add] at a b
    rw [a, m2 u, mul_comm (tH τ 1 0 0), b]
    linear_combination -thD τ 0 0 (1 / 4) ^ 2 * m1 u
  · simp only [show ∀ x : ℂ, x ^ 4 = (x ^ 2) ^ 2 from fun x => by ring, (k1 _).1, (k2 _).1, (k3 _).1]; ring
  · rw [d0, d1, d2, (k1 0).1, (k2 0).1, (k3 0).1]; ring
  · rw [d0, d1, d3, (k1 0).1, (k2 0).1, (k3 0).1]; ring
  · have a := (jacobiTheta_shifted_product_formula h (u + w) u).1
    rw [add_sub_cancel_left, e, mul_zero] at a
    rw [(k0 _).2, (k0 _).2, (k0 _).1, (k0 _).1]
    linear_combination (thD τ 0 0 0 * thD τ (1 / 2) 2 0 - thD τ 0 2 0 * thD τ (1 / 2) 0 0) / 2 * a

end MumfordTateTateForms.LG
