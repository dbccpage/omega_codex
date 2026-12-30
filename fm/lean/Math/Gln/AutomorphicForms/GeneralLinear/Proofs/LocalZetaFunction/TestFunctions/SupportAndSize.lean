import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.TestFunctions.TransformMajorant
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.TestFunctions.LocalBallTransform
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.TestFunctions.BallDecomposition

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalTestFunctionFourierTransform
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.MatrixZetaSizeBound GeneralLinearForms.Proofs₂.MatrixZetaFourierTransform

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem decayFunction_le_mul_of_integral (P : ℕ) (e c : (Ad k)ˣ) (he : IsIntegralAdele₂ e.val) (x : Ad k) : gz P c x ≤ gz P (e * c) x := by
  unfold gz
  by_cases h : IsIntegralAdele₂ (c.val * x)
  · rw [if_pos h, if_pos (by rw [Units.val_mul, mul_assoc]; exact integralAdele_mul₂ he h)]
  · rw [if_neg h]; split_ifs <;> positivity

theorem norm_Fl_le_pow (hp : St_psi) (v : Pl k) (D : (Ad k)ˣ) (x₀ : Mx n (v.adicCompletion k)) (t : v.adicCompletion k) {m : ℝ} (hm : 0 ≤ m)
    (y : Mx n (v.adicCompletion k)) : ‖BallIndicatorTransform₂ v D x₀ t m y‖ ≤ (‖t‖ * m) ^ (n * n) := by
  unfold BallIndicatorTransform₂
  rw [norm_mul, RCLike.norm_conj, (hp k).2.1, one_mul]
  split_ifs
  · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  · rw [norm_zero]; positivity

theorem ballIndicatorTransform_eq_zero (v : Pl k) (D : (Ad k)ˣ) (x₀ : Mx n (v.adicCompletion k)) (t : v.adicCompletion k) (m : ℝ)
    (y : Mx n (v.adicCompletion k)) (h : ¬ ∀ a b, ‖t * pv v (D⁻¹).val * y a b‖ ≤ 1) : BallIndicatorTransform₂ v D x₀ t m y = 0 := by
  unfold BallIndicatorTransform₂; rw [if_neg h, mul_zero]

theorem kap (hl : IdeleLogNormProperties k) (v : Pl k) (L Ms : (Ad k)ˣ) (hMs : IsModulus₂ {v} Ms) {m : ℝ} (hm : 0 < m) :
    ((Real.exp (n * n * ln (L * Ms)) : ℝ) : ℂ) = (((‖pv v (L * Ms).val‖ * m) ^ (n * n) : ℝ) : ℂ) *
      ((Real.exp (n * n * ln L) / (‖pv v L.val‖ * m) ^ (n * n) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul]
  congr 1
  have h1 : ln Ms = Real.log ‖pv v Ms.val‖ := by
    rw [hl.fin Ms {v} hMs.1 (fun u hu => hMs.2.2 u (by simpa using hu)), Finset.sum_singleton]
  have h2 : Real.exp (n * n * Real.log ‖pv v Ms.val‖) = ‖pv v Ms.val‖ ^ (n * n) := by
    rw [← Nat.cast_mul, Real.exp_nat_mul, Real.exp_log (norm_component_idele_pos_and_inv v Ms).1]
  have p := (norm_component_idele_pos_and_inv v L).1
  rw [hl.mul, mul_add, Real.exp_add, h1, h2, Units.val_mul, map_mul, norm_mul, mul_pow, mul_pow, mul_pow]
  field_simp

theorem exists_bound_and_support_bound_of_mem_TsF {K : Type} [NormedField K] {Ψ : Mx n K → ℂ} (hΨ : Ψ ∈ TsF K n) : ∃ C R : ℝ, 0 < R ∧ (∀ w, ‖Ψ w‖ ≤ C) ∧ ∀ w, Ψ w ≠ 0 → ∀ a b, ‖w a b‖ ≤ R := by
  obtain ⟨C, hC⟩ := hΨ.1.continuous.bounded_above_of_compact_support hΨ.2
  obtain ⟨R, hR⟩ := hΨ.2.isCompact.isBounded.exists_norm_le
  refine ⟨C, |R| + 1, by positivity, hC, fun w hw a b => ?_⟩
  have h1 := hR w (subset_tsupport _ hw)
  calc ‖w a b‖ ≤ ‖w a‖ := norm_le_pi_norm _ b
    _ ≤ ‖w‖ := norm_le_pi_norm _ a
    _ ≤ R := h1
    _ ≤ |R| + 1 := (le_abs_self R).trans (by linarith)

end GeneralLinearForms.Proofs₂.LocalTestFunctionFourierTransform
