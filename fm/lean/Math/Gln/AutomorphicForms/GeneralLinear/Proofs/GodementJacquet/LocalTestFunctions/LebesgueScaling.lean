import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RealPrincipalSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.LocalTestFunctionsRealPlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem tinv_one_real_eq_one (hwl : ConverseTheoremPreliminaries.InverseTransposeLongWeylRules) (n : ℕ) : transposeInverse₃ (1 : GL (Fin n) ℝ) = 1 := by
  have h := ((hwl ℝ n).1 1 1).1
  rw [mul_one] at h
  exact (mul_eq_left.1 h.symm)

theorem mem_OO_iff_tinv_eq (hwl : ConverseTheoremPreliminaries.InverseTransposeLongWeylRules) (n : ℕ) (o : GL (Fin n) ℝ) : o ∈ OO n ↔ transposeInverse₃ o = o := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact tinv_one_real_eq_one hwl n
  | mul x y _ _ hx hy => rw [((hwl ℝ n).1 x y).1, hx, hy]
  | inv x _ hx =>
    have h := ((hwl ℝ n).1 x⁻¹ x).1
    rw [inv_mul_cancel, tinv_one_real_eq_one hwl, hx] at h
    exact (eq_inv_of_mul_eq_one_left h.symm)

theorem coe_OO_eq_setOf_tinv_eq (hwl : ConverseTheoremPreliminaries.InverseTransposeLongWeylRules) (n : ℕ) : (OO n : Set (GL (Fin n) ℝ)) = {x | transposeInverse₃ x = x} := by
  ext o; exact mem_OO_iff_tinv_eq hwl n o

theorem det_one (hwl : ConverseTheoremPreliminaries.InverseTransposeLongWeylRules) {n : ℕ} {o : GL (Fin n) ℝ} (h : transposeInverse₃ o = o) : ‖o.val.det‖ = 1 := by
  have h1 := ((hwl ℝ n).1 o o).2.2
  rw [h] at h1
  have h2 : GeneralLinearGroup.det o * GeneralLinearGroup.det o = 1 := by
    nth_rewrite 1 [h1]; exact inv_mul_cancel _
  have h3 : o.val.det * o.val.det = 1 := congrArg Units.val h2
  have h4 : ‖o.val.det‖ * ‖o.val.det‖ = 1 := by rw [← norm_mul, h3, norm_one]
  nlinarith [norm_nonneg o.val.det]

theorem int1 : ∃ N : ℕ, Integrable (fun t : ℝ => ((1 + ‖t‖) ^ N)⁻¹) volume := by
  refine ⟨2, ?_⟩
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
  refine h.congr (Eventually.of_forall fun t => ?_)
  have : (0 : ℝ) ≤ 1 + ‖t‖ := by positivity
  simp only [Real.rpow_neg this]
  norm_cast

theorem map_volume_mul_left_eq_smul (a : ℝ) (ha : a ≠ 0) : (volume : Measure ℝ).map (a * ·) = ENNReal.ofReal ‖a‖⁻¹ • volume := by
  rw [Real.map_volume_mul_left ha, abs_inv, Real.norm_eq_abs]

end GeneralLinearForms.GodementJacquet.LocalTestFunctionsRealPlace
