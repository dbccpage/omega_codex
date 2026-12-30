import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.PrescribedWhittakerWeight
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.WhittakerCoefficient
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Gauges.NormLowerBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.HaarMeasure.WeightedL1

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestVectorInfinitePlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.EisensteinSums

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem height_mul_jE_le (ht : St_ht) (g : G k (m + 1)) (x : GL (Fin (m + 1)) (EE k)) : hh (g * jE x) ≤ hh g * (2 * nm x) := by
  have h1 := ((ht k (m + 1)).one g).2.2.2 (jE x)
  have h0 := ((ht k (m + 1)).one g).1
  rw [(ht k (m + 1)).jE] at h1
  have h2 := GeneralLinearForms.Proofs₂.ArchimedeanNormLowerBound.one_le_matrixNorm x
  refine h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))

theorem norm_apply_mul_archimedean_le (ht : St_ht) {F : G k (m + 1) → ℂ} {C : ℝ} {r : ℕ} (hb : ∀ g, ‖F g‖ ≤ C * hh g ^ r) (g : G k (m + 1))
    (x : GL (Fin (m + 1)) (EE k)) : ‖F (g * jE x)‖ ≤ |C| * (2 * hh g) ^ r * nm x ^ r := by
  have h0 := ((ht k (m + 1)).one (g * jE x)).1
  have h3 : hh (g * jE x) ^ r ≤ (hh g * (2 * nm x)) ^ r :=
    pow_le_pow_left₀ (le_trans zero_le_one h0) (height_mul_jE_le ht g x) r
  calc ‖F (g * jE x)‖ ≤ C * hh (g * jE x) ^ r := hb _
    _ ≤ |C| * (hh g * (2 * nm x)) ^ r :=
      mul_le_mul (le_abs_self C) h3 (pow_nonneg (le_trans zero_le_one h0) r) (abs_nonneg C)
    _ = _ := by rw [mul_pow, mul_pow, mul_pow]; ring

theorem lint (ht : St_ht) (ν : Measure (GL (Fin (m + 1)) (EE k))) {F : G k (m + 1) → ℂ} {C : ℝ} {r : ℕ}
    (hb : ∀ g, ‖F g‖ ≤ C * hh g ^ r) (g : G k (m + 1)) (κ : GL (Fin (m + 1)) (EE k) → ℂ) :
    ∫⁻ x, ‖F (g * jE x) * κ x‖ₑ ∂ν ≤
      ENNReal.ofReal (|C| * (2 * hh g) ^ r) * ∫⁻ x, ‖κ x‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν := by
  have h0 := ((ht k (m + 1)).one g).1
  have hA : 0 ≤ |C| * (2 * hh g) ^ r := mul_nonneg (abs_nonneg C) (pow_nonneg (by linarith) r)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  show ‖F (g * jE x) * κ x‖ₑ ≤ ENNReal.ofReal (|C| * (2 * hh g) ^ r) * (‖κ x‖ₑ * ENNReal.ofReal (nm x ^ r))
  rw [enorm_mul, ← ofReal_norm (F (g * jE x)), mul_comm ‖κ x‖ₑ, ← mul_assoc, ← ENNReal.ofReal_mul hA]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (norm_apply_mul_archimedean_le ht hb g x)) _

theorem intg (hc : St_cmp) (ht : St_ht) (ν : Measure (GL (Fin (m + 1)) (EE k))) {F : G k (m + 1) → ℂ} {C : ℝ} {r : ℕ}
    (hF : Continuous F) (hb : ∀ g, ‖F g‖ ≤ C * hh g ^ r) (g : G k (m + 1)) {κ : GL (Fin (m + 1)) (EE k) → ℂ}
    (hκ : Measurable κ) (hfin : ∫⁻ x, ‖κ x‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν < ⊤) :
    Integrable (fun x => F (g * jE x) * κ x) ν := by
  refine ⟨((hF.comp (continuous_const.mul (hc k (m + 1)).cont.2.1)).measurable.mul hκ).aestronglyMeasurable, ?_⟩
  exact lt_of_le_of_lt (lint ht ν hb g κ) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)

theorem matrixSize_le_of_norm_sub_one_le (x : GL (Fin (m + 1)) (EE k)) (h : ‖x.val - 1‖ ≤ 1 / 2) :
    nm x ≤ 3 * ‖(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (EE k))‖ + 1 / 2 := by
  have h1 : ‖x.val‖ ≤ ‖(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (EE k))‖ + 1 / 2 := by
    have : x.val = 1 + (x.val - 1) := by abel
    rw [this]; exact (norm_add_le _ _).trans (by linarith)
  have h2 : ‖x.inv‖ ≤ ‖(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (EE k))‖ + ‖x.inv‖ * (1 / 2) := by
    have : x.inv = 1 - x.inv * (x.val - 1) := by rw [mul_sub, x.inv_val, mul_one]; abel
    calc ‖x.inv‖ = ‖1 - x.inv * (x.val - 1)‖ := by rw [← this]
      _ ≤ ‖(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (EE k))‖ + ‖x.inv * (x.val - 1)‖ := norm_sub_le _ _
      _ ≤ _ := by
        have := (norm_mul_le x.inv (x.val - 1)).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
        linarith
  unfold nm
  linarith

theorem beta_fin (ν : Measure (GL (Fin (m + 1)) (EE k))) (r : ℕ) {β : GL (Fin (m + 1)) (EE k) → ℝ} {ε : ℝ} (hε : ε ≤ 1 / 2)
    (hs : ∀ x, β x ≠ 0 → ‖x.val - 1‖ ≤ ε) (hi : Integrable β ν) :
    ∫⁻ x, ‖(β x : ℂ)‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν < ⊤ := by
  set B := 3 * ‖(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (EE k))‖ + 1 / 2
  have h1 : ∫⁻ x, ‖(β x : ℂ)‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν ≤ ∫⁻ x, ENNReal.ofReal (B ^ r) * ‖β x‖ₑ ∂ν := by
    refine lintegral_mono fun x => ?_
    show ‖(β x : ℂ)‖ₑ * ENNReal.ofReal (nm x ^ r) ≤ ENNReal.ofReal (B ^ r) * ‖β x‖ₑ
    have e : ‖(β x : ℂ)‖ₑ = ‖β x‖ₑ := by rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
    rw [e, mul_comm]
    by_cases h0 : β x = 0
    · simp [h0]
    · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (GeneralLinearForms.Proofs₂.WeightedL1Norm.zero_le_matrixSize x)
        (matrixSize_le_of_norm_sub_one_le x ((hs x h0).trans hε)) r)) _
  refine lt_of_le_of_lt h1 ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hi.2

end GeneralLinearForms.Proofs₂.TestVectorInfinitePlaces
