import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ZetaIntegralIwasawa
import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeriesConvergence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriTateIntegrals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → St_pS := by
  intro hq hq3 hsatU hbas hcmp hpsi hcusp hchar hmat hunim hcos hiwa hwl hco1 hco2 hlc hlc2 hlevj hclsp hclX hclA hipT k _ _ v n μ _ f Ψ s hint
  haveI := (hlc k v).1
  have hq1 : 1 < q v := by have := (hq k).1 v; linarith
  have hq0 : 0 < q v := by linarith
  set A : ℤ → Set (Mx n (v.adicCompletion k)) := fun e => {x | Valued.v (Matrix.of x).det = WithZero.exp (-e)} with hA
  have hdet : Continuous fun x : Mx n (v.adicCompletion k) => (Matrix.of x).det := Continuous.matrix_det continuous_id
  have hAn : ∀ e, A e = {x | ‖(Matrix.of x).det‖ = q v ^ (-e)} := by
    intro e; ext x
    exact ((hbas k).nrm v (Matrix.of x).det).2.1 e
  have hAm : ∀ e, MeasurableSet (A e) := by
    intro e
    rw [hAn e]
    exact (isClosed_eq hdet.norm continuous_const).measurableSet
  have hAd : Pairwise (Function.onFun Disjoint A) := by
    intro e e' hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    have h1 : WithZero.exp (-e) = WithZero.exp (-e') := hx.symm.trans hx'
    exact hne (neg_injective (WithZero.exp_injective h1))
  set Hf : Mx n (v.adicCompletion k) → ℂ := fun x => ex0 f x * Ψ x * exp ((s - (n + 1) / 2) * Real.log ‖(Matrix.of x).det‖) with hHf
  have h1 := hasSum_integral_iUnion hAm hAd hint.integrableOn
  have h2 : ∫ x in ⋃ e, A e, Hf x ∂muM μ n n = ∫ x, Hf x ∂muM μ n n := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have h3 : ¬ IsUnit (Matrix.of x) := by
      intro hu
      apply hx
      have hd0 : (Matrix.of x).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
      have hv0 : Valued.v (Matrix.of x).det ≠ 0 := (Valuation.ne_zero_iff _).mpr hd0
      exact Set.mem_iUnion.mpr ⟨-(WithZero.log (Valued.v (Matrix.of x).det)), by
        show Valued.v (Matrix.of x).det = WithZero.exp (-(-(WithZero.log (Valued.v (Matrix.of x).det))))
        rw [neg_neg, WithZero.exp_log hv0]⟩
    simp only [hHf, ex0, dif_neg h3, zero_mul]
  rw [h2] at h1
  have h4 : (fun e : ℤ => exp (-(s - (n + 1) / 2) * e * Real.log (q v)) * LocalZetaFunction.LocalMatrixIntegral μ (MonoidHom.id _) (LocalZetaFunction.restrictToDetValuation e Ψ) f 1) = fun e : ℤ => ∫ x in A e, Hf x ∂muM μ n n := by
    funext e
    rw [LocalZetaFunction.LocalMatrixIntegral, ← integral_const_mul, ← integral_indicator (hAm e)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show exp (-(s - (n + 1) / 2) * e * Real.log (q v)) * (ex0 (fun y => f (1 * (MonoidHom.id _) y)) x * LocalZetaFunction.restrictToDetValuation e Ψ x) = (A e).indicator Hf x
    have e0 : (fun y => f (1 * (MonoidHom.id (GL (Fin n) (v.adicCompletion k))) y)) = f := by funext y; simp
    rw [e0]
    by_cases hx : x ∈ A e
    · rw [Set.indicator_of_mem hx]
      have hx1 : Valued.v (Matrix.of x).det = WithZero.exp (-e) := hx
      have hx2 : ‖(Matrix.of x).det‖ = q v ^ (-e) := by
        have : x ∈ {x | ‖(Matrix.of x).det‖ = q v ^ (-e)} := by rw [← hAn e]; exact hx
        exact this
      simp only [hHf, LocalZetaFunction.restrictToDetValuation, if_pos hx1, hx2, Real.log_zpow]
      have e5 : (s - (n + 1) / 2) * ((((-e : ℤ) : ℝ) * Real.log (q v) : ℝ) : ℂ) = -(s - (n + 1) / 2) * e * Real.log (q v) := by push_cast; ring
      rw [e5]; ring
    · rw [Set.indicator_of_notMem hx]
      have hx1 : ¬ Valued.v (Matrix.of x).det = WithZero.exp (-e) := hx
      simp only [LocalZetaFunction.restrictToDetValuation, if_neg hx1, mul_zero]
  rw [h4]; exact h1

end GeneralLinearForms.Proofs₂.IwahoriTateIntegrals
