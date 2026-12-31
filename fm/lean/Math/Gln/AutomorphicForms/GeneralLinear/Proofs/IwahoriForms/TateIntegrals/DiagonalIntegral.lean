import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.TateIntegrals.ShellSummability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TateDiagonalIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.BigCellSupportInduction (chr_cont)

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → TateCharacterIntegralOverShells → TateIntegralOverLargeBall := by
  intro hq1 _ _ hb _ _ _ _ _ _ _ _ _ _ _ lcF _ _ _ _ _ _ tate k _ _ v μ _ χ ρ hχ
  have B := hb k
  have hq : 1 < q v := by have := (hq1 k).1 v; linarith
  have q0 : 0 < q v := by linarith
  have pr : ProperSpace (v.adicCompletion k) := (lcF k v).1
  have hχc := chr_cont hχ
  obtain ⟨d, c₀, hc₀, ht⟩ := tate k v μ χ ρ hχ
  refine ⟨d, c₀, q v ^ (1 - d), hc₀, fun z s R u hz hX hR => ?_⟩
  have R0 : 0 ≤ R := (zpow_pos q0 _).le.trans hR
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : v.adicCompletion k) R).exists_bound_of_continuousOn
    (f := fun x => χ (u * x)) (hχc.comp (continuous_const.mul continuous_id)).continuousOn
  have hC' : ∀ x : v.adicCompletion k, ‖x‖ ≤ R → ‖χ (u * x)‖ ≤ C := fun x hx => hC x (mem_closedBall_zero_iff.2 hx)
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC' 0 (by rw [norm_zero]; exact R0))
  have hint : IntegrableOn (fR χ z s R u) (⋃ e, ValuationShell v e) μ :=
    integrableOn_iUnion_of_summable_integral_norm (int_sh B lcF hq μ hχc z s hz R u)
      (Summable.of_nonneg_of_le (fun e => integral_nonneg fun x => norm_nonneg _) (integral_norm_valuationShell_le B lcF hq μ χ z s hz R u C hC')
        (summable_shell_bound B lcF hq μ z s hX R C C0))
  have hzero : ∀ x, x ∉ ⋃ e, ValuationShell v e → fR χ z s R u x = 0 := fun x hx => by
    rw [sh_union v x hx, fR, IwahoriForms.dE, if_pos rfl, mul_zero, ite_self]
  show Integrable (fR χ z s R u) μ ∧ (‖u‖ = 1 → ∫ x, fR χ z s R u x ∂μ = _)
  refine ⟨hint.integrable_of_forall_notMem_eq_zero hzero, fun hu => ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  refine (hasSum_integral_iUnion (sh_meas B v) (sh_disj v) hint).unique ?_
  have X0 : z * qs v s ≠ 0 := mul_ne_zero hz (by rw [qs, Ne, Complex.cpow_eq_zero_iff]; exact fun h => q0.ne' (by exact_mod_cast h.1))
  have Q0 : (q v : ℂ) ≠ 0 := by exact_mod_cast q0.ne'
  have ef : (fun e : ℤ => ∫ x in ValuationShell v e, fR χ z s R u x ∂μ) = fun e : ℤ => (c₀ : ℂ) * (z * qs v s) ^ e *
      (if d ≤ e then 1 - (q v : ℂ)⁻¹ else if e + 1 = d then -(q v : ℂ)⁻¹ else 0) := by
    funext e
    rw [setIntegral_congr_fun (sh_meas B v e) (fun x hx => f_sh B hq χ z s hz R u hx), integral_const_mul]
    have := ht u e hu
    rw [show ∫ x in ValuationShell v e, χ (u * x) ∂μ = _ from this]
    by_cases he : d - 1 ≤ e
    · rw [kap, if_pos ((zpow_le_zpow_right₀ hq.le (by omega)).trans hR), mul_zpow, _root_.zpow_neg]
      field_simp
    · rw [if_neg (by omega), if_neg (by omega), mul_zero, mul_zero, mul_zero]
  rw [ef]
  have := hasSum_shell_closedForm (z * qs v s) hX X0 (q v : ℂ) Q0 c₀ d
  rw [← mul_assoc (q v : ℂ)] at this
  exact this

end GeneralLinearForms.Proofs₂.TateDiagonalIntegral
