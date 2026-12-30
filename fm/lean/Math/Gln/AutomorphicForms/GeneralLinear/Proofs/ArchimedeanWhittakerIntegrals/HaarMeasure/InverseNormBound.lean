import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.TateFunctionalEquation

open Filter Complex Matrix MeasureTheory Set SchwartzMap
open scoped Classical ComplexConjugate ENNReal Topology Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.HaarGroupIntegrability
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem pow_mul_one_add_inv_pow_mul_div_le {m P K : ℝ} (hm : 0 < m) (hP : 1 ≤ P) (hK : 1 ≤ K) (a N q n : ℕ) (h : m ≤ K * P ^ a) :
    (P ^ N * (1 + m⁻¹)) ^ q * m ^ (n + q) / m ^ n ≤ (2 * K) ^ q * P ^ ((N + a) * q) := by
  have hP0 : 0 < P := by linarith
  have e : (P ^ N * (1 + m⁻¹)) ^ q * m ^ (n + q) / m ^ n = (P ^ N * (1 + m)) ^ q := by
    have e1 : 1 + m⁻¹ = (1 + m) / m := by field_simp; ring
    rw [e1, pow_add, mul_pow, mul_pow, div_pow]; field_simp
  rw [e]
  have h1 : 1 ≤ K * P ^ a := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hP)
  have h2 : P ^ N * (1 + m) ≤ 2 * K * P ^ (N + a) := by
    calc P ^ N * (1 + m) ≤ P ^ N * (2 * (K * P ^ a)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      _ = 2 * K * P ^ (N + a) := by rw [pow_add]; ring
  calc (P ^ N * (1 + m)) ^ q ≤ (2 * K * P ^ (N + a)) ^ q := pow_le_pow_left₀ (by positivity) h2 q
    _ = _ := by rw [mul_pow, ← pow_mul]

theorem inv_le_one_add_inv_pow {t : ℝ} (ht : 0 < t) {d : ℕ} (hd : 1 ≤ d) : t⁻¹ ≤ 1 + (t ^ d)⁻¹ := by
  rcases le_total 1 t with h | h
  · have := inv_le_one_of_one_le₀ h
    have : 0 ≤ (t ^ d)⁻¹ := by positivity
    linarith
  · have h1 : t ^ d ≤ t := by
      calc t ^ d ≤ t ^ 1 := pow_le_pow_of_le_one ht.le h hd
        _ = t := pow_one t
    have := inv_anti₀ (by positivity) h1
    linarith

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem one_le_realDegree₂ : 1 ≤ dd 𝕜 := by
  unfold dd; exact Module.finrank_pos

theorem det_bd (A : Matrix (Fin n) (Fin n) 𝕜) (M : ℝ) (h : ∀ i j, ‖A i j‖ ≤ M) : ‖A.det‖ ≤ n ! * M ^ n := by
  have := Matrix.det_le (abv := NormedField.toAbsoluteValue 𝕜) (A := A) (x := M) h
  simp only [nsmul_eq_mul, Fintype.card_fin] at this
  exact this

def P (x : Mx n 𝕜) : ℝ := 1 + ‖x‖

theorem P_one (x : Mx n 𝕜) : 1 ≤ P x := by unfold P; linarith [norm_nonneg x]

theorem ent_le (x : Mx n 𝕜) (a b : Fin n) : ‖x a b‖ ≤ P x := by
  have := (norm_le_pi_norm (x a) b).trans (norm_le_pi_norm x a)
  unfold P; linarith

theorem det_P (x : Mx n 𝕜) : ‖(of x).det‖ ≤ n ! * P x ^ n := det_bd _ _ (ent_le x)

theorem md_det_le_factorial_pow_mul_P_pow (x : Mx n 𝕜) : md (of x).det ≤ (n ! : ℝ) ^ dd 𝕜 * P x ^ (n * dd 𝕜) := by
  unfold md
  calc ‖(of x).det‖ ^ dd 𝕜 ≤ (n ! * P x ^ n) ^ dd 𝕜 := pow_le_pow_left₀ (norm_nonneg _) (det_P x) _
    _ = _ := by rw [mul_pow, ← pow_mul]

theorem adj_P (x : Mx n 𝕜) (a b : Fin n) : ‖(of x).adjugate a b‖ ≤ n ! * P x ^ n := by
  rw [Matrix.adjugate_apply]
  apply det_bd
  intro i j
  by_cases h : i = b
  · subst h
    rw [Matrix.updateRow_self]
    by_cases h2 : j = a
    · subst h2; simpa using P_one x
    · rw [Pi.single_eq_of_ne h2]; simpa using (zero_le_one.trans (P_one x))
  · rw [Matrix.updateRow_ne h]; exact ent_le x i j

theorem inv_P (x : GL (Fin n) 𝕜) : ‖(fun a b => x⁻¹.val a b : Mx n 𝕜)‖ ≤
    n ! * P (fun a b => x.val a b : Mx n 𝕜) ^ n * (1 + (md (dt x).val)⁻¹) := by
  have hdet : x.val.det ≠ 0 := by
    have := (Matrix.isUnit_iff_isUnit_det _).1 x.isUnit
    exact this.ne_zero
  have hp := P_one (fun a b => x.val a b : Mx n 𝕜)
  have hm : (0 : ℝ) < ‖x.val.det‖ := norm_pos_iff.2 hdet
  have h0 : 0 ≤ n ! * P (fun a b => x.val a b : Mx n 𝕜) ^ n * (1 + (md (dt x).val)⁻¹) := by
    have : 0 ≤ (md (dt x).val)⁻¹ := by unfold md; positivity
    positivity
  refine (pi_norm_le_iff_of_nonneg h0).2 fun a => (pi_norm_le_iff_of_nonneg h0).2 fun b => ?_
  rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, norm_smul, norm_inv, mul_comm]
  apply mul_le_mul (adj_P (fun a b => x.val a b : Mx n 𝕜) a b) _ (by positivity) (by positivity)
  exact inv_le_one_add_inv_pow hm one_le_realDegree₂

end GeneralLinearForms.Proofs₂.HaarGroupIntegrability
