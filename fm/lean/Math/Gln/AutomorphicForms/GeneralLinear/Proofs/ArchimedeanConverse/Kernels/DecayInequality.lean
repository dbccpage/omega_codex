import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Kernels.UnipotentElement

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelRapidDecay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse

variable {n : ℕ}
open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation

def RightConvolution₇ (ν : Measure (GL (Fin n) ℝ)) (W κ : GL (Fin n) ℝ → ℂ) (p : GL (Fin n) ℝ) : ℂ := ∫ x, W (p * x) * κ x ∂ν

variable (ν : Measure (GL (Fin n) ℝ)) {W κ : GL (Fin n) ℝ → ℂ} {C c : ℝ} {r : ℕ}

lemma V_eq (hU : ∀ u x, Uni u → W (u * x) = ek (c * sup 0 u) * W x) (u q : GL (Fin n) ℝ) (hu : Uni u) :
    RightConvolution₇ ν W κ (u * q) = ek (c * sup 0 u) * RightConvolution₇ ν W κ q := by
  unfold RightConvolution₇
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show W (u * q * x) * κ x = ek (c * sup 0 u) * (W (q * x) * κ x)
  rw [mul_assoc u q x, hU u _ hu]; ring

lemma V_pow (hU : ∀ u x, Uni u → W (u * x) = ek (c * sup 0 u) * W x) (u q : GL (Fin n) ℝ) (hu : Uni u) (j : ℕ) :
    RightConvolution₇ ν W κ (u ^ j * q) = ek (c * sup 0 u) ^ j * RightConvolution₇ ν W κ q := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_assoc, V_eq ν hU u _ hu, ih, pow_succ']; ring

lemma arith {N : ℕ} {a P CN I0 S σ γ b D m : ℝ} (ha : 0 ≤ a) (hP : 0 ≤ P) (hI : 0 ≤ I0) (hγ : 0 < γ) (hb : 1 ≤ b) (hm : 0 ≤ m)
    (hσ : σ * (2 * γ * b) = 1) (hS0 : 0 ≤ S) (hS : S ≤ m * (m * (σ * D ^ 2))) (h2 : 2 ^ N * a ≤ P * (CN * S ^ N)) :
    a * (1 + b) ^ N ≤ P * (|CN| + I0) * (2 + m ^ 2 * D ^ 2 / γ) ^ N := by
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hσb : σ * b = 1 / (2 * γ) := by rw [eq_div_iff (by positivity)]; linarith
  have hSb : S * b ≤ 2 + m ^ 2 * D ^ 2 / γ := by
    have e : m * (m * (σ * D ^ 2)) * b = m ^ 2 * D ^ 2 / γ / 2 := by
      have : m * (m * (σ * D ^ 2)) * b = m ^ 2 * D ^ 2 * (σ * b) := by ring
      rw [this, hσb]; field_simp
    have hq : 0 ≤ m ^ 2 * D ^ 2 / γ := by positivity
    have := mul_le_mul_of_nonneg_right hS hb0.le
    linarith
  have h1 : a * (1 + b) ^ N ≤ a * (2 * b) ^ N :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) N) ha
  have h3 : CN * S ^ N ≤ |CN| * S ^ N := mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hS0 _)
  have hbN : 0 ≤ b ^ N := pow_nonneg hb0.le _
  calc a * (1 + b) ^ N ≤ a * (2 * b) ^ N := h1
    _ = (2 ^ N * a) * b ^ N := by rw [mul_pow]; ring
    _ ≤ (P * (|CN| * S ^ N)) * b ^ N :=
        mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_left h3 hP)) hbN
    _ = P * |CN| * (S * b) ^ N := by rw [mul_pow]; ring
    _ ≤ P * |CN| * (2 + m ^ 2 * D ^ 2 / γ) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hS0 hb0.le) hSb N) (mul_nonneg hP (abs_nonneg _))
    _ ≤ _ := by
        have hq : 0 ≤ m ^ 2 * D ^ 2 / γ := by positivity
        have : 0 ≤ (2 + m ^ 2 * D ^ 2 / γ) ^ N := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hP) this

end GeneralLinearForms.Proofs₂.KernelRapidDecay
