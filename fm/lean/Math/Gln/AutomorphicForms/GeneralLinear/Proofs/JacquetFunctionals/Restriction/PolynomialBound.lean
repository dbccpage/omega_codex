import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Restriction.UnitaryPoint

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetRestrictionBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem mp_norm (t : 𝕜) (s : ℂ) : ‖mp t s‖ = Real.exp (s.re * Real.log (md t)) := by
  rw [mp, Complex.norm_exp]; simp

theorem norm_character_eq_exp_log_modulus (e : CharacterEntry) (t : 𝕜ˣ) : ‖ch e t‖ = Real.exp (e.2.re * Real.log (md t.val)) := by
  have : ‖(cc t.val / ‖t.val‖) ^ e.1‖ = 1 := by
    rw [norm_zpow, norm_div, CellWordDerivatives.cc_norm, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 t.ne_zero), _root_.one_zpow]
  rw [ArchimedeanWhittaker.ch, norm_mul, this, one_mul, Complex.norm_exp]; simp

theorem kap_inv (e : CharacterEntry) {v : 𝕜} (h0 : v ≠ 0) {t : ℝ} (ht : 1 ≤ t) (hv : ‖v‖ ^ 2 * t = 1) (m : ℕ) :
    ‖(ch e (Units.mk0 v h0) * mp v (-(m : ℂ) / 2))⁻¹‖ ≤ t ^ ((dd 𝕜 : ℝ) / 2 * e.2.re) := by
  have t0 : 0 < t := by linarith
  have v0 : 0 < ‖v‖ := norm_pos_iff.2 h0
  have l1 : Real.log (md v) = -((dd 𝕜 : ℝ) / 2) * Real.log t := by
    have := congrArg Real.log hv
    rw [Real.log_mul (by positivity) t0.ne', Real.log_pow, Real.log_one] at this
    rw [md, Real.log_pow]
    push_cast at this
    linear_combination ((dd 𝕜 : ℝ) / 2) * this
  have lt : 0 ≤ Real.log t := Real.log_nonneg ht
  rw [norm_inv, norm_mul, norm_character_eq_exp_log_modulus, mp_norm, ← Real.exp_add, ← Real.exp_neg, Real.rpow_def_of_pos t0, Units.val_mk0, l1]
  apply Real.exp_le_exp.2
  have : (-(m : ℂ) / 2).re = -(m : ℝ) / 2 := by simp
  rw [this]
  have : 0 ≤ (m : ℝ) / 2 * ((dd 𝕜 : ℝ) / 2) * Real.log t := by positivity
  nlinarith [this]

theorem fin (A C0 B E t p M' K' : ℝ) (c : ℝ) (r k d : ℕ) (ht : 1 ≤ t) (hp : 0 ≤ p) (hpt : p ≤ t) (hB : 0 ≤ B) (hK : 0 ≤ K') (hK' : K' ≤ t ^ E) (hM0 : 0 ≤ M') (hc : 0 ≤ c)
    (hM : M' ≤ (c * (1 + p) ^ k) ^ d) :
    K' * M' * (A * (1 + p) ^ r * (C0 * B)) ≤ |A| * |C0| * c ^ d * 2 ^ (k * d + r) * B * t ^ (((k * d + r : ℕ) : ℝ) + E) := by
  have t0 : 0 < t := by linarith
  have e2 : (1 + p) ^ (k * d + r) ≤ 2 ^ (k * d + r) * t ^ (k * d + r) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have q : 0 ≤ t ^ E := (Real.rpow_pos_of_pos t0 _).le
  rw [Real.rpow_add t0, Real.rpow_natCast]
  calc K' * M' * (A * (1 + p) ^ r * (C0 * B)) ≤ K' * M' * (|A| * (1 + p) ^ r * (|C0| * B)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (le_abs_self _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_mul C0, abs_of_nonneg hB, abs_of_nonneg (by positivity : 0 ≤ (1 + p) ^ r)]
    _ ≤ t ^ E * (c * (1 + p) ^ k) ^ d * (|A| * (1 + p) ^ r * (|C0| * B)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul hK' hM hM0 q) (by positivity)
    _ = |A| * |C0| * c ^ d * B * t ^ E * (1 + p) ^ (k * d + r) := by rw [mul_pow, pow_add, pow_mul]; ring
    _ ≤ |A| * |C0| * c ^ d * B * t ^ E * (2 ^ (k * d + r) * t ^ (k * d + r)) := mul_le_mul_of_nonneg_left e2 (by positivity)
    _ = _ := by ring

end GeneralLinearForms.Proofs₂.JacquetRestrictionBound
