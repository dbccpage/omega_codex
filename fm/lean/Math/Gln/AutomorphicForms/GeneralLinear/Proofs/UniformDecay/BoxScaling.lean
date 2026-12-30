import Gln.AutomorphicForms.GeneralLinear.UniformDecay.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Continuation.EqualRank
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.CoefficientBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UniformDecayContinuation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.UniformDecay
open GeneralLinearForms.Proofs₂.ContinuationEqualRank
open GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant (isIntegralAdele_mul decayWeight_nonneg₃ measurable_decayWeight)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem zr_inv_eq_zr_neg (L : IdeleLogNormProperties k) (x : ℝ) : (zr k x)⁻¹ = zr k (-x) :=
  inv_eq_of_mul_eq_one_right (by
    rw [← L.zr'.2, add_neg_cancel]
    have := L.zr'.2 0 0
    rw [add_zero] at this
    exact left_eq_mul.1 this)

theorem geo (X A B e w : ℝ) (Q R : ℕ) (hX : 0 ≤ X) (hA : 0 ≤ A) (hB : 0 ≤ B) (he : 0 ≤ e) (hw : 1 ≤ w)
    (h1 : X ≤ A / w ^ (2 * Q + R)) (h2 : X ≤ B * e ^ 2 * w ^ R) : X ≤ Real.sqrt (A * B) * e / w ^ Q := by
  have w0 : 0 < w := by linarith
  have hY : 0 ≤ Real.sqrt (A * B) * e / w ^ Q := by positivity
  rw [← pow_le_pow_iff_left₀ hX hY two_ne_zero]
  have h3 : X ^ 2 ≤ (A / w ^ (2 * Q + R)) * (B * e ^ 2 * w ^ R) := by
    rw [sq]; exact mul_le_mul h1 h2 hX (by positivity)
  refine h3.trans (le_of_eq ?_)
  rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hA hB), ← pow_mul, pow_add]
  field_simp
  ring

theorem box_scal (hb : AdeleComponentProperties k) (hl : IdeleLogNormProperties k) (N₀ : ℕ) (hN : N₀ ≠ 0) (z : Ad k) (hz : IsIntegralAdele₂ ((N₀ : Ad k) * z)) (B : ℝ)
    (hB : ‖pinf z‖ ≤ B) :
    (zr k (-((Module.finrank ℚ k : ℝ) * Real.log (N₀ * (1 + B))))).val * ((N₀ : Ad k) * z) ∈ box 1 := by
  have d0 : (0 : ℝ) < Module.finrank ℚ k := by exact_mod_cast Module.finrank_pos
  have B0 : 0 ≤ B := (norm_nonneg _).trans hB
  have N1 : (1 : ℝ) ≤ N₀ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
  have l0 : 0 < (N₀ : ℝ) * (1 + B) := by positivity
  refine ⟨?_, fun v => ?_⟩
  · rw [map_mul, (hl.zr _).2.1, map_mul, map_natCast]
    have e1 : Real.exp (-((Module.finrank ℚ k : ℝ) * Real.log (N₀ * (1 + B))) / Module.finrank ℚ k) = ((N₀ : ℝ) * (1 + B))⁻¹ := by
      rw [neg_div, mul_div_cancel_left₀ _ d0.ne', Real.exp_neg, Real.exp_log l0]
    rw [e1, ← Algebra.smul_def, norm_smul, Real.norm_of_nonneg (by positivity)]
    have n1 : ‖((N₀ : EE k)) * pinf z‖ ≤ N₀ * B :=
      (norm_mul_le _ _).trans (mul_le_mul ((Nat.norm_cast_le N₀).trans (by
        simpa using mul_le_mul_of_nonneg_left norm_one_EE (Nat.cast_nonneg N₀))) hB (norm_nonneg _) (Nat.cast_nonneg _))
    rw [inv_mul_le_iff₀ l0]
    nlinarith
  · rw [map_mul, (hl.zr _).2.2 v, one_mul]
    exact hz v

end GeneralLinearForms.Proofs₂.UniformDecayContinuation
