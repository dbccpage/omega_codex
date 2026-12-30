import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ZetaIntegralIwasawa
import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeriesConvergence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.TateCharacterOrthogonality
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms

theorem chr_cont {k : Type} [Field k] [NumberField k] {v : Pl k} {χ : v.adicCompletion k → ℂ} {ρ : ℝ} (h : LocalZetaFunction.Chr χ ρ) : Continuous χ := by
  rw [continuous_iff_continuousAt]
  intro x
  have h1 : ∀ᶠ y in nhds x, χ y = χ x := by
    filter_upwards [Metric.ball_mem_nhds x h.pos] with y hy
    have h2 : ‖y - x‖ ≤ ρ := by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hy).le
    have h3 := h.add x (y - x)
    rw [add_sub_cancel, h.one _ h2, mul_one] at h3
    exact h3
  exact (continuousAt_const (y := χ x)).congr (h1.mono fun y hy => hy.symm)

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → CharacterIntegralOverBall := by
  intro hq hq3 hsatU hbas hcmp hpsi hcusp hchar hmat hunim hcos hiwa hwl hco1 hco2 hlc hlc2 hlevj hclsp hclX hclA hipT k _ _ v μ _ χ ρ R u hχ
  haveI := (hlc k v).1
  have hc : Continuous fun x : v.adicCompletion k => χ (x * u) := (chr_cont hχ).comp (continuous_id.mul continuous_const)
  have hB : MeasurableSet (Metric.closedBall (0 : v.adicCompletion k) R) := Metric.isClosed_closedBall.measurableSet
  have hmem : ∀ x : v.adicCompletion k, ‖x‖ ≤ R ↔ x ∈ Metric.closedBall (0 : v.adicCompletion k) R := fun x => by simp
  have hfun : (fun x : v.adicCompletion k => if ‖x‖ ≤ R then χ (x * u) else 0) = (Metric.closedBall (0 : v.adicCompletion k) R).indicator fun x => χ (x * u) := by
    funext x
    by_cases hx : ‖x‖ ≤ R
    · rw [if_pos hx, Set.indicator_of_mem ((hmem x).mp hx)]
    · rw [if_neg hx, Set.indicator_of_notMem fun h => hx ((hmem x).mpr h)]
  have hint : Integrable (fun x : v.adicCompletion k => if ‖x‖ ≤ R then χ (x * u) else 0) μ := by
    rw [hfun, integrable_indicator_iff hB]
    exact hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  refine ⟨hint, ?_⟩
  by_cases htriv : ∀ x : v.adicCompletion k, ‖x‖ ≤ R → χ (x * u) = 1
  · rw [if_pos htriv, hfun, integral_indicator hB]
    have h1 : ∫ x in Metric.closedBall (0 : v.adicCompletion k) R, χ (x * u) ∂μ = ∫ _x in Metric.closedBall (0 : v.adicCompletion k) R, (1 : ℂ) ∂μ :=
      setIntegral_congr_fun hB fun x hx => htriv x ((hmem x).mpr hx)
    rw [h1, setIntegral_const]; simp
  · rw [if_neg htriv]
    push_neg at htriv
    obtain ⟨x₁, hx₁, hne⟩ := htriv
    set f : v.adicCompletion k → ℂ := fun x => if ‖x‖ ≤ R then χ (x * u) else 0 with hf
    have hsh : ∀ x, f (x + x₁) = χ (x₁ * u) * f x := by
      intro x
      have hiff : ‖x + x₁‖ ≤ R ↔ ‖x‖ ≤ R := by
        constructor
        · intro h
          have h2 := (((hbas k).nrm v (x + x₁)).2.2 (-x₁)).2
          rw [add_neg_cancel_right, norm_neg] at h2
          exact h2.trans (max_le h hx₁)
        · intro h
          exact ((((hbas k).nrm v x).2.2 x₁).2).trans (max_le h hx₁)
      simp only [hf]
      by_cases hx : ‖x‖ ≤ R
      · rw [if_pos hx, if_pos (hiff.mpr hx), add_mul, hχ.add, mul_comm]
      · rw [if_neg hx, if_neg fun h => hx (hiff.mp h), mul_zero]
    have h3 : ∫ x, f (x + x₁) ∂μ = ∫ x, f x ∂μ := integral_add_right_eq_self f x₁
    simp_rw [hsh] at h3
    rw [integral_const_mul] at h3
    have h4 : (χ (x₁ * u) - 1) * ∫ x, f x ∂μ = 0 := by rw [sub_mul, h3, one_mul, sub_self]
    exact (mul_eq_zero.mp h4).resolve_left (sub_ne_zero.mpr hne)

end GeneralLinearForms.Proofs₂.TateCharacterOrthogonality
