import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.FactorisableVectors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseDualKernels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse

variable {n : ℕ}

theorem pow_bd (x K a : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (h : ∀ k : ℕ, x ^ k ≤ K * a ^ k) : x ≤ a := by
  by_contra hc
  push Not at hc
  have h1 : 1 < x / a := (one_lt_div ha).2 hc
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt K h1
  have := h k
  rw [div_pow, lt_div_iff₀ (pow_pos ha k)] at hk
  linarith

theorem scalar_mul_val (z : ℝˣ) (y : GL (Fin n) ℝ) (a b : Fin n) : (blockScalarDiagonal n z * y).val a b = z.val * y.val a b := by
  simp [blockScalarDiagonal, Matrix.diagonal_mul]

theorem scalar_mul_inv (z : ℝˣ) (y : GL (Fin n) ℝ) (a b : Fin n) : (blockScalarDiagonal n z * y).inv a b = y.inv a b * z⁻¹.val := by
  have : (blockScalarDiagonal n z * y).inv = y.inv * (blockScalarDiagonal n z).inv := rfl
  rw [this]
  simp [blockScalarDiagonal, Matrix.mul_diagonal]

theorem bn_dia_mul_le (z : ℝˣ) (y : GL (Fin n) ℝ) : bn (blockScalarDiagonal n z * y) ≤ (‖z.val‖ + ‖z.val‖⁻¹) * bn y := by
  have hz : 0 < ‖z.val‖ := norm_pos_iff.2 z.ne_zero
  have h1 : 1 ≤ ‖z.val‖ + ‖z.val‖⁻¹ := by
    rcases le_total 1 ‖z.val‖ with h | h
    · have := inv_pos.2 hz; linarith
    · have := (one_le_inv₀ hz).2 h; linarith
  unfold bn
  rw [mul_add, mul_one, Finset.mul_sum]
  refine add_le_add h1 (Finset.sum_le_sum fun a _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [scalar_mul_val, scalar_mul_inv, norm_mul, norm_mul]
  have e : ‖(z⁻¹).val‖ = ‖z.val‖⁻¹ := by simp
  rw [e]
  have := inv_pos.2 hz
  have p1 := norm_nonneg (y.val a b)
  have p2 := norm_nonneg (y.inv a b)
  nlinarith [mul_nonneg this.le p1, mul_nonneg hz.le p2]

theorem norm_centralCharacter_le (W : GL (Fin n) ℝ → ℂ) (C : ℝ) (r : ℕ) (ω : ℝˣ → ℂ) (hW : ∀ x, ‖W x‖ ≤ C * bn x ^ r) (hω : ∀ z g, W (blockScalarDiagonal n z * g) = ω z * W g)
    (g₀ : GL (Fin n) ℝ) (h0 : W g₀ ≠ 0) (z : ℝˣ) : ‖ω z‖ ≤ (‖z.val‖ + ‖z.val‖⁻¹) ^ r := by
  have hz : 0 < ‖z.val‖ := norm_pos_iff.2 z.ne_zero
  have ha : 0 < ‖z.val‖ + ‖z.val‖⁻¹ := by have := inv_pos.2 hz; linarith
  have hb : ∀ x : GL (Fin n) ℝ, 0 ≤ bn x := fun x => by unfold bn; positivity
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hW g₀)
    by_contra hc
    push Not at hc
    have h2 : 0 < bn g₀ ^ r := pow_pos (by unfold bn; positivity) r
    nlinarith
  have it : ∀ k : ℕ, W ((blockScalarDiagonal n z) ^ k * g₀) = ω z ^ k * W g₀ ∧ bn ((blockScalarDiagonal n z) ^ k * g₀) ≤ (‖z.val‖ + ‖z.val‖⁻¹) ^ k * bn g₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, hω, ih.1]
      refine ⟨by ring, (bn_dia_mul_le z _).trans ?_⟩
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih.2 ha.le
  have hn : 0 < ‖W g₀‖ := norm_pos_iff.2 h0
  refine pow_bd _ (C * bn g₀ ^ r / ‖W g₀‖) _ (norm_nonneg _) (pow_pos ha r) fun k => ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hn]
  calc ‖ω z‖ ^ k * ‖W g₀‖ = ‖W ((blockScalarDiagonal n z) ^ k * g₀)‖ := by rw [(it k).1, norm_mul, norm_pow]
    _ ≤ C * bn ((blockScalarDiagonal n z) ^ k * g₀) ^ r := hW _
    _ ≤ C * ((‖z.val‖ + ‖z.val‖⁻¹) ^ k * bn g₀) ^ r := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hb _) (it k).2 r) hC
    _ = C * bn g₀ ^ r * ((‖z.val‖ + ‖z.val‖⁻¹) ^ r) ^ k := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k r]; ring

end GeneralLinearForms.Proofs₂.ConverseDualKernels
