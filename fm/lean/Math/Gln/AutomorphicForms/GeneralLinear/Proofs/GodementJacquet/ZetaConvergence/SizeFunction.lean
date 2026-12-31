import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.LocalMeasures

open Matrix MeasureTheory

namespace GeneralLinearForms.GodementJacquet.ZetaIntegrability

section
variable {K : Type} [NormedField K] {n : ℕ}

theorem ent_le (x : Fin n → Fin n → K) (a b : Fin n) : ‖x a b‖ ≤ ‖x‖ :=
  (norm_le_pi_norm (x a) b).trans (norm_le_pi_norm x a)

theorem det_bd {A : Matrix (Fin n) (Fin n) K} {X : ℝ} (h : ∀ a b, ‖A a b‖ ≤ X) :
    ‖A.det‖ ≤ n.factorial * X ^ n := by
  have h' : ∀ a b, NormedField.toAbsoluteValue K (A a b) ≤ X := h
  calc ‖A.det‖ = NormedField.toAbsoluteValue K A.det := rfl
    _ ≤ (Fintype.card (Fin n)).factorial • X ^ (Fintype.card (Fin n)) := Matrix.det_le h'
    _ = n.factorial * X ^ n := by simp [nsmul_eq_mul]

theorem det_le' (x : Fin n → Fin n → K) : ‖(of x).det‖ ≤ n.factorial * (1 + ‖x‖) ^ n :=
  det_bd fun a b => (ent_le x a b).trans (by linarith [norm_nonneg x])

theorem adj_le (x : Fin n → Fin n → K) (a b : Fin n) :
    ‖(of x).adjugate a b‖ ≤ n.factorial * (1 + ‖x‖) ^ n := by
  rw [adjugate_apply]
  apply det_bd
  intro i j
  rw [updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp <;> linarith [norm_nonneg x]
  · exact (ent_le x i j).trans (by linarith [norm_nonneg x])

theorem inv_ent (x : Fin n → Fin n → K) (hx : (of x).det ≠ 0) (a b : Fin n) :
    ‖(of x)⁻¹ a b‖ = ‖(of x).det‖⁻¹ * ‖(of x).adjugate a b‖ := by
  rw [inv_def, Matrix.smul_apply, smul_eq_mul, norm_mul, Ring.inverse_eq_inv', norm_inv]

theorem sz_eq (x : Fin n → Fin n → K) (h : IsUnit (of x)) :
    sz h.unit = 1 + ∑ a, ∑ b, (‖x a b‖ + ‖(of x)⁻¹ a b‖) := by
  unfold sz
  congr 1
  have h1 : h.unit.val = of x := h.unit_spec
  have h2 : h.unit.inv = (of x)⁻¹ := by
    have := coe_units_inv h.unit
    rw [h1] at this; exact this
  simp only [h1, h2]
  rfl

theorem szD (x : Fin n → Fin n → K) (h : IsUnit (of x)) :
    ‖(of x).det‖ * sz h.unit ≤ ((1 + 2 * n ^ 2) * n.factorial) * (1 + ‖x‖) ^ (n + 1) := by
  have hd : (of x).det ≠ 0 := ((isUnit_iff_isUnit_det _).mp h).ne_zero
  have hD : 0 < ‖(of x).det‖ := norm_pos_iff.mpr hd
  set X := 1 + ‖x‖ with hX
  have X1 : 1 ≤ X := by linarith [norm_nonneg x]
  have hXn : X ^ n ≤ X ^ (n + 1) := pow_le_pow_right₀ X1 (Nat.le_succ n)
  have hf : (0 : ℝ) ≤ n.factorial := by positivity
  have hDle : ‖(of x).det‖ ≤ n.factorial * X ^ n := det_le' x
  rw [sz_eq x h, mul_add, mul_one, Finset.mul_sum]
  have key : ∀ a b, ‖(of x).det‖ * (‖x a b‖ + ‖(of x)⁻¹ a b‖) ≤ 2 * (n.factorial * X ^ (n + 1)) := by
    intro a b
    rw [mul_add, inv_ent x hd, ← mul_assoc, mul_inv_cancel₀ hD.ne', one_mul]
    have e1 : ‖(of x).det‖ * ‖x a b‖ ≤ n.factorial * X ^ n * X :=
      mul_le_mul hDle ((ent_le x a b).trans (by linarith)) (norm_nonneg _) (by positivity)
    have e2 := adj_le x a b
    rw [mul_assoc, ← pow_succ] at e1
    rw [← hX] at e2
    have e3 := mul_le_mul_of_nonneg_left hXn hf
    linarith
  have hs : ∑ a, ‖(of x).det‖ * ∑ b, (‖x a b‖ + ‖(of x)⁻¹ a b‖) ≤
      ∑ _a : Fin n, ∑ _b : Fin n, 2 * (n.factorial * X ^ (n + 1)) := by
    apply Finset.sum_le_sum; intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro b _
    exact key a b
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have : ‖(of x).det‖ ≤ n.factorial * X ^ (n + 1) := hDle.trans (by nlinarith)
  nlinarith

end

end GeneralLinearForms.GodementJacquet.ZetaIntegrability
