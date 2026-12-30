import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ScalarTranslation
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriLabelledSeriesFirst
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → FiniteRepresentativesModUnits := by
  intro hq hq3 hsatU hbas hcmp hpsi hcusp hchar hmat hunim hcos hiwa hwl hco1 hco2 hlc hlc2 hlevj hclsp hclX hclA hipT k _ _ v ϖ t hL
  obtain ⟨hϖ, ht0, ht1⟩ := hL
  haveI := (hlc k v).1
  have hq1 : 1 < q v := by have := (hq k).1 v; linarith
  have hq0 : 0 < q v := by linarith
  have hnϖ : ‖(ϖ : v.adicCompletion k)‖ = q v ^ (-1 : ℤ) := (((hbas k).nrm v ϖ.val).2.1 1).mp hϖ
  have hnz : ∀ e : ℤ, ‖((ϖ ^ e : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖ = q v ^ (-e) := by
    intro e; rw [Units.val_zpow_eq_zpow_val, norm_zpow, hnϖ, ← zpow_mul]; congr 1; ring
  have hcpt : IsCompact (Metric.sphere (0 : v.adicCompletion k) 1) := isCompact_sphere 0 1
  obtain ⟨T, hTs, hTf, hcov⟩ := hcpt.finite_cover_balls (norm_pos_iff.mpr ht0)
  have hT0 : ∀ x ∈ T, x ≠ 0 := by
    rintro x hx rfl
    have := hTs hx; simp at this
  refine ⟨hTf.toFinset.attach.image fun x => Units.mk0 x.1 (hT0 x.1 (hTf.mem_toFinset.mp x.2)), fun x => ?_⟩
  have hv0 : Valued.v x.val ≠ 0 := (Valuation.ne_zero_iff _).mpr x.ne_zero
  set j : ℤ := -(WithZero.log (Valued.v x.val)) with hj
  have hnx : ‖x.val‖ = q v ^ (-j) := (((hbas k).nrm v x.val).2.1 j).mp (by rw [hj, neg_neg, WithZero.exp_log hv0])
  set u : (v.adicCompletion k)ˣ := (ϖ ^ j)⁻¹ * x with hu
  have hnu : ‖u.val‖ = 1 := by
    rw [hu, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, hnz, hnx]
    exact inv_mul_cancel₀ (zpow_pos hq0 _).ne'
  have hmem : u.val ∈ Metric.sphere (0 : v.adicCompletion k) 1 := by simpa using hnu
  obtain ⟨r, hr, hur⟩ := Set.mem_iUnion₂.mp (hcov hmem)
  have hnr : ‖r‖ = 1 := by simpa using hTs hr
  set ru : (v.adicCompletion k)ˣ := Units.mk0 r (hT0 r hr) with hru
  refine ⟨ru, Finset.mem_image.mpr ⟨⟨r, hTf.mem_toFinset.mpr hr⟩, Finset.mem_attach _ _, rfl⟩, j, ru⁻¹ * u, ?_, ?_⟩
  · have e1 : ((ru⁻¹ * u : (v.adicCompletion k)ˣ) : v.adicCompletion k) - 1 = r⁻¹ * (u.val - r) := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, hru, Units.val_mk0, mul_sub, inv_mul_cancel₀ (hT0 r hr)]
    rw [e1, norm_mul, norm_inv, hnr, inv_one, one_mul, ← dist_eq_norm]
    exact (Metric.mem_ball.mp hur).le
  · rw [hu]; group

end GeneralLinearForms.Proofs₂.IwahoriLabelledSeriesFirst
