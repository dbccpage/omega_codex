import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ZetaIntegralIwasawa
import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeriesConvergence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankOneTateIntegral₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms

theorem exUnif {k : Type} [Field k] [NumberField k] (v : Pl k) : ∃ ϖ : (v.adicCompletion k)ˣ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have h1 : Valued.v ((π : k) : v.adicCompletion k) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact hπ
  have h0 : ((π : k) : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact WithZero.exp_ne_zero.symm h1
  exact ⟨Units.mk0 _ h0, h1⟩

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → CharacterIntegralOverBall → TateCharacterIntegralOverShells := by
  intro hq hq3 hsatU hbas hcmp hpsi hcusp hchar hmat hunim hcos hiwa hwl hco1 hco2 hlc hlc2 hlevj hclsp hclX hclA hipT hpO k _ _ v μ _ χ ρ hχ
  haveI := (hlc k v).1
  obtain ⟨ϖ, hϖ⟩ := exUnif v
  have hq1 : 1 < q v := by have := (hq k).1 v; linarith
  have hq0 : 0 < q v := by linarith
  have hlq : 0 < Real.log (q v) := Real.log_pos hq1
  have hnϖ : ‖(ϖ : v.adicCompletion k)‖ = q v ^ (-1 : ℤ) := (((hbas k).nrm v ϖ.val).2.1 1).mp hϖ
  have hnz : ∀ e : ℤ, ‖(ϖ : v.adicCompletion k) ^ e‖ = q v ^ (-e) := by
    intro e; rw [norm_zpow, hnϖ, ← zpow_mul]; congr 1; ring
  have hz0 : ∀ e : ℤ, (ϖ : v.adicCompletion k) ^ e ≠ 0 := fun e => zpow_ne_zero _ ϖ.ne_zero
  set vol : ℤ → ℝ := fun e => μ.real (Metric.closedBall (0 : v.adicCompletion k) (q v ^ (-e))) with hvol
  set c₀ := vol 0 with hc₀
  have hc₀pos : 0 < c₀ := by
    have h1 : 0 < μ (Metric.closedBall (0 : v.adicCompletion k) (q v ^ (-(0 : ℤ)))) := Metric.measure_closedBall_pos μ 0 (by simp)
    have h2 : μ (Metric.closedBall (0 : v.adicCompletion k) (q v ^ (-(0 : ℤ)))) ≠ ⊤ := (isCompact_closedBall 0 _).measure_lt_top.ne
    exact ENNReal.toReal_pos h1.ne' h2
  have hvole : ∀ e : ℤ, vol e = q v ^ (-e) * c₀ := by
    intro e
    have h1 := ((hlc k v).2.2 μ inferInstance).2.1 ((ϖ : v.adicCompletion k) ^ e) (hz0 e)
    have h2 := congrArg (fun ν : Measure (v.adicCompletion k) => ν (Metric.closedBall 0 (q v ^ (-e)))) h1
    rw [Measure.map_apply (measurable_const_mul _) Metric.isClosed_closedBall.measurableSet, Measure.smul_apply, smul_eq_mul] at h2
    have h3 : (fun x => (ϖ : v.adicCompletion k) ^ e * x) ⁻¹' Metric.closedBall 0 (q v ^ (-e)) = Metric.closedBall 0 (q v ^ (-(0 : ℤ))) := by
      ext x
      simp only [Set.mem_preimage, mem_closedBall_zero_iff, norm_mul, hnz, neg_zero, zpow_zero]
      rw [mul_le_iff_le_one_right (zpow_pos hq0 _)]
    rw [h3] at h2
    have h4 := congrArg ENNReal.toReal h2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), hnz] at h4
    show (μ (Metric.closedBall 0 (q v ^ (-e)))).toReal = q v ^ (-e) * (μ (Metric.closedBall 0 (q v ^ (-(0 : ℤ))))).toReal
    rw [h4, ← mul_assoc, mul_inv_cancel₀ (zpow_pos hq0 _).ne', one_mul]
  set d : ℤ := ⌈-Real.log ρ / Real.log (q v)⌉ with hd
  have hde : ∀ e : ℤ, q v ^ (-e) ≤ ρ ↔ d ≤ e := by
    intro e
    rw [hd, Int.ceil_le, div_le_iff₀ hlq, ← Real.log_le_log_iff (zpow_pos hq0 _) hχ.pos, Real.log_zpow]
    push_cast
    constructor <;> intro h <;> linarith
  refine ⟨d, c₀, hc₀pos, fun u e hu => ?_⟩
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hI : ∀ e : ℤ, ∫ x, (if ‖x‖ ≤ q v ^ (-e) then χ (x * u) else 0) ∂μ = if d ≤ e then ((q v ^ (-e) * c₀ : ℝ) : ℂ) else 0 := by
    intro e
    rw [(hpO k v μ χ ρ (q v ^ (-e)) u hχ).2]
    by_cases hd' : d ≤ e
    · rw [if_pos hd', if_pos fun x hx => hχ.one _ (by rw [norm_mul, hu, mul_one]; exact hx.trans ((hde e).mpr hd')), ← hvole e]
    · rw [if_neg hd', if_neg]
      intro hall
      have h1 : ρ < ‖(ϖ : v.adicCompletion k) ^ e‖ := by rw [hnz]; exact not_le.mp fun h => hd' ((hde e).mp h)
      obtain ⟨y, hy, hne⟩ := hχ.non _ h1
      apply hne
      have h2 := hall ((ϖ : v.adicCompletion k) ^ e * y * u⁻¹) (by
        rw [norm_mul, norm_mul, norm_inv, hu, inv_one, mul_one, hnz]
        exact mul_le_of_le_one_right (zpow_pos hq0 _).le hy)
      rwa [inv_mul_cancel_right₀ hu0] at h2
  have hshell : {x : v.adicCompletion k | Valued.v x = WithZero.exp (-e)} = Metric.closedBall 0 (q v ^ (-e)) \ Metric.closedBall 0 (q v ^ (-(e + 1))) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_diff, mem_closedBall_zero_iff, not_le]
    rw [((hbas k).nrm v x).2.1 e]
    constructor
    · intro h
      rw [h]
      exact ⟨le_rfl, zpow_lt_zpow_right₀ hq1 (by omega)⟩
    · rintro ⟨h1, h2⟩
      have hx0 : x ≠ 0 := by rintro rfl; rw [norm_zero] at h2; exact absurd h2 (not_lt.mpr (zpow_pos hq0 _).le)
      have hv0 : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx0
      have h3 : ‖x‖ = q v ^ (-(-(WithZero.log (Valued.v x)))) := (((hbas k).nrm v x).2.1 _).mp (by rw [neg_neg, WithZero.exp_log hv0])
      rw [h3] at h1 h2 ⊢
      have k1 := (zpow_le_zpow_iff_right₀ hq1).mp h1
      have k2 := (zpow_lt_zpow_iff_right₀ hq1).mp h2
      congr 1; omega
  have hmB : ∀ e : ℤ, MeasurableSet (Metric.closedBall (0 : v.adicCompletion k) (q v ^ (-e))) := fun e => Metric.isClosed_closedBall.measurableSet
  have hsub : Metric.closedBall (0 : v.adicCompletion k) (q v ^ (-(e + 1))) ⊆ Metric.closedBall 0 (q v ^ (-e)) :=
    Metric.closedBall_subset_closedBall (zpow_le_zpow_right₀ hq1.le (by omega))
  have hball : ∀ e : ℤ, ∫ x in Metric.closedBall (0 : v.adicCompletion k) (q v ^ (-e)), χ (u * x) ∂μ = if d ≤ e then ((q v ^ (-e) * c₀ : ℝ) : ℂ) else 0 := by
    intro e
    rw [← hI e, ← integral_indicator (hmB e)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show (Metric.closedBall (0 : v.adicCompletion k) (q v ^ (-e))).indicator (fun x => χ (u * x)) x = if ‖x‖ ≤ q v ^ (-e) then χ (x * u) else 0
    by_cases hx : ‖x‖ ≤ q v ^ (-e)
    · rw [if_pos hx, Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hx), mul_comm]
    · rw [if_neg hx, Set.indicator_of_notMem fun h => hx (mem_closedBall_zero_iff.mp h)]
  have hintOn : IntegrableOn (fun x => χ (u * x)) (Metric.closedBall (0 : v.adicCompletion k) (q v ^ (-e))) μ := by
    have h1 := (hpO k v μ χ ρ (q v ^ (-e)) u hχ).1
    rw [← integrable_indicator_iff (hmB e)]
    refine h1.congr (Eventually.of_forall fun x => ?_)
    show (if ‖x‖ ≤ q v ^ (-e) then χ (x * u) else 0) = (Metric.closedBall (0 : v.adicCompletion k) (q v ^ (-e))).indicator (fun x => χ (u * x)) x
    by_cases hx : ‖x‖ ≤ q v ^ (-e)
    · rw [if_pos hx, Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hx), mul_comm]
    · rw [if_neg hx, Set.indicator_of_notMem fun h => hx (mem_closedBall_zero_iff.mp h)]
  rw [hshell, integral_diff (hmB _) hintOn hsub, hball e, hball (e + 1)]
  have hqc : (q v : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hz1 : ((q v ^ (-(e + 1)) * c₀ : ℝ) : ℂ) = c₀ * (q v : ℂ) ^ (-e) * (q v : ℂ)⁻¹ := by
    push_cast
    rw [neg_add, zpow_add₀ hqc, zpow_neg_one]; ring
  have hz2 : ((q v ^ (-e) * c₀ : ℝ) : ℂ) = c₀ * (q v : ℂ) ^ (-e) := by push_cast; ring
  by_cases h1 : d ≤ e
  · rw [if_pos h1, if_pos (by omega : d ≤ e + 1), if_pos h1, hz1, hz2]; ring
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : e + 1 = d
    · rw [if_pos (by omega : d ≤ e + 1), if_pos h2, hz1]; ring
    · rw [if_neg (by omega : ¬ d ≤ e + 1), if_neg h2]; ring

end GeneralLinearForms.Proofs₂.RankOneTateIntegral₂
