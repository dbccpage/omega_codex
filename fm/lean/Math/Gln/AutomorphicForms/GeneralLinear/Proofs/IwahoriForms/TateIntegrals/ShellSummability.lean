import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.TateIntegrals.ShellSum
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TateDiagonalIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.ZetaIntegralSphereVolume (vol_sph)
open GeneralLinearForms.Proofs₂.BigCellSupportInduction (chr_cont)

variable {k : Type} [Field k] [NumberField k] {v : Pl k}

def fR (χ : v.adicCompletion k → ℂ) (z s : ℂ) (R : ℝ) (u x : v.adicCompletion k) : ℂ :=
  if ‖x‖ ≤ R then χ (x * u) * IwahoriForms.dE v z s x else 0
def kap (v : Pl k) (z s : ℂ) (R : ℝ) (e : ℤ) : ℂ := if q v ^ (-e) ≤ R then (z * qs v s * q v) ^ e else 0

theorem f_sh (B : AdeleComponentProperties k) (hq : 1 < q v) (χ : v.adicCompletion k → ℂ) (z s : ℂ) (hz : z ≠ 0) (R : ℝ) (u : v.adicCompletion k) {e : ℤ}
    {x : v.adicCompletion k} (hx : x ∈ ValuationShell v e) : fR χ z s R u x = kap v z s R e * χ (u * x) := by
  rw [fR, kap, (sh_norm B).1 hx, dE_eq_zpow_of_mem_shell B hq z s hz hx, mul_comm x u]
  split_ifs
  · ring
  · rw [zero_mul]

theorem int_sh (B : AdeleComponentProperties k) (lcF : GodementJacquet.AdicCompletionProperMeasure) (hq : 1 < q v) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure]
    {χ : v.adicCompletion k → ℂ} (hχ : Continuous χ) (z s : ℂ) (hz : z ≠ 0) (R : ℝ) (u : v.adicCompletion k) (e : ℤ) :
    IntegrableOn (fR χ z s R u) (ValuationShell v e) μ := by
  have pr : ProperSpace (v.adicCompletion k) := (lcF k v).1
  have hc : Continuous fun x => kap v z s R e * χ (u * x) := continuous_const.mul (hχ.comp (continuous_const.mul continuous_id))
  exact ((hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 _)).mono_set (sh_ball B v e)).congr_fun
    (fun x hx => (f_sh B hq χ z s hz R u hx).symm) (sh_meas B v e)

theorem sh_fin (B : AdeleComponentProperties k) (lcF : GodementJacquet.AdicCompletionProperMeasure) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (e : ℤ) : μ (ValuationShell v e) < ⊤ := by
  have pr : ProperSpace (v.adicCompletion k) := (lcF k v).1
  exact lt_of_le_of_lt (measure_mono (sh_ball B v e)) (isCompact_closedBall _ _).measure_lt_top

theorem integral_norm_valuationShell_le (B : AdeleComponentProperties k) (lcF : GodementJacquet.AdicCompletionProperMeasure) (hq : 1 < q v) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure]
    (χ : v.adicCompletion k → ℂ) (z s : ℂ) (hz : z ≠ 0) (R : ℝ) (u : v.adicCompletion k) (C : ℝ)
    (hC : ∀ x : v.adicCompletion k, ‖x‖ ≤ R → ‖χ (u * x)‖ ≤ C) (e : ℤ) :
    ∫ x in ValuationShell v e, ‖fR χ z s R u x‖ ∂μ ≤ ‖kap v z s R e‖ * C * μ.real (ValuationShell v e) := by
  have h1 : ∀ x ∈ ValuationShell v e, ‖‖fR χ z s R u x‖‖ ≤ ‖kap v z s R e‖ * C := by
    intro x hx
    rw [norm_norm, f_sh B hq χ z s hz R u hx, norm_mul]
    by_cases h : q v ^ (-e) ≤ R
    · exact mul_le_mul_of_nonneg_left (hC x (by rw [(sh_norm B).1 hx]; exact h)) (norm_nonneg _)
    · rw [kap, if_neg h, norm_zero, zero_mul, zero_mul]
  exact (le_abs_self _).trans (norm_setIntegral_le_of_norm_le_const (sh_fin B lcF μ e) h1)

theorem summable_shell_bound (B : AdeleComponentProperties k) (lcF : GodementJacquet.AdicCompletionProperMeasure) (hq : 1 < q v) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (z s : ℂ)
    (hX : ‖z * qs v s‖ < 1) (R C : ℝ) (hC : 0 ≤ C) : Summable fun e : ℤ => ‖kap v z s R e‖ * C * μ.real (ValuationShell v e) := by
  have q0 : 0 < q v := by linarith
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc.unif_ex v
  refine Summable.of_nat_of_neg ?_ ?_
  · refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
      ((summable_geometric_of_lt_one (norm_nonneg _) hX).mul_right (C * ((1 - (q v)⁻¹) * (μ {x : v.adicCompletion k | ‖x‖ ≤ 1}).toReal)))
    have e1 : μ.real (ValuationShell v (j : ℤ)) = (q v)⁻¹ ^ j * (1 - (q v)⁻¹) * (μ {x : v.adicCompletion k | ‖x‖ ≤ 1}).toReal := vol_sph B lcF μ hϖ j
    have e2 : ‖kap v z s R (j : ℤ)‖ ≤ ‖z * qs v s‖ ^ j * q v ^ j := by
      rw [kap]; split_ifs
      · rw [zpow_natCast, norm_pow, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg q0.le]
      · rw [norm_zero]; positivity
    have h3 : 0 ≤ (1 - (q v)⁻¹) * (μ {x : v.adicCompletion k | ‖x‖ ≤ 1}).toReal :=
      mul_nonneg (by have := inv_lt_one_of_one_lt₀ hq; linarith) ENNReal.toReal_nonneg
    rw [e1]
    calc ‖kap v z s R (j : ℤ)‖ * C * ((q v)⁻¹ ^ j * (1 - (q v)⁻¹) * (μ {x : v.adicCompletion k | ‖x‖ ≤ 1}).toReal)
        = ‖kap v z s R (j : ℤ)‖ * ((q v)⁻¹ ^ j * (C * ((1 - (q v)⁻¹) * (μ {x : v.adicCompletion k | ‖x‖ ≤ 1}).toReal))) := by ring
      _ ≤ ‖z * qs v s‖ ^ j * q v ^ j * ((q v)⁻¹ ^ j * (C * ((1 - (q v)⁻¹) * (μ {x : v.adicCompletion k | ‖x‖ ≤ 1}).toReal))) :=
          mul_le_mul_of_nonneg_right e2 (by positivity)
      _ = _ := by rw [inv_pow]; field_simp
  · obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt R hq
    refine summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun j hj => ?_
    have hj' : N ≤ j := by rw [Finset.mem_range] at hj; omega
    rw [kap, if_neg, norm_zero, zero_mul, zero_mul]
    rw [neg_neg, zpow_natCast, not_le]
    exact lt_of_lt_of_le hN (pow_le_pow_right₀ hq.le hj')

end GeneralLinearForms.Proofs₂.TateDiagonalIntegral
