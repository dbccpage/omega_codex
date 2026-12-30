import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.PrincipalSeriesZeta.IntegrandMeasurable

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TateBorelIntegration
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms

theorem pure {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] (P : Measure X) [SFinite P]
    (ν : Measure Y) [SFinite ν] (M : Measure Z) (φ : X × Y → Z) (hφ : Measurable φ) (w : X → ℝ) (hw : Measurable w)
    (w0 : ∀ x, 0 ≤ w x) (c : ℝ) (c0 : 0 < c)
    (hmap : ((P.withDensity fun b => ENNReal.ofReal (w b)).prod ν).map φ = ENNReal.ofReal c • M)
    (H : Z → ℂ) (hH : Measurable H) (hI : Integrable (fun x : X × Y => H (φ x) * ((w x.1 : ℝ) : ℂ)) (P.prod ν)) :
    Integrable H M ∧ (c : ℂ) * ∫ x, H x ∂M = ∫ x : X × Y, H (φ x) * ((w x.1 : ℝ) : ℂ) ∂(P.prod ν) := by
  have hm : Measurable fun b => ENNReal.ofReal (w b) := ENNReal.measurable_ofReal.comp hw
  have hm2 : Measurable fun z : X × Y => ENNReal.ofReal (w z.1) := hm.comp measurable_fst
  have hlt : ∀ᵐ z ∂(P.prod ν), ENNReal.ofReal (w z.1) < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have e : ∀ x : X × Y, (ENNReal.ofReal (w x.1)).toReal • H (φ x) = H (φ x) * ((w x.1 : ℝ) : ℂ) := fun x => by
    rw [ENNReal.toReal_ofReal (w0 _), Complex.real_smul, mul_comm]
  rw [prod_withDensity_left hm] at hmap
  have hI2 : Integrable (fun x => H (φ x)) ((P.prod ν).withDensity fun z => ENNReal.ofReal (w z.1)) := by
    rw [integrable_withDensity_iff_integrable_smul' hm2 hlt]
    simpa only [e] using hI
  have hI3 : Integrable H (ENNReal.ofReal c • M) := by
    rw [← hmap]
    exact (integrable_map_measure hH.aestronglyMeasurable hφ.aemeasurable).2 hI2
  refine ⟨(integrable_smul_measure (ENNReal.ofReal_pos.2 c0).ne' ENNReal.ofReal_ne_top).1 hI3, ?_⟩
  have h1 : ∫ x, H x ∂(ENNReal.ofReal c • M) = (c : ℂ) * ∫ x, H x ∂M := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal c0.le, Complex.real_smul]
  rw [← h1, ← hmap, integral_map hφ.aemeasurable hH.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hm2 hlt]
  simp only [e]

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → GodementJacquet.BorelIwasawaIntegration → MatrixIntegrationIwasawa := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lcF lcF2 _ _ _ _ _ ibor k _ _ v n μ hμ ν hν
  have pr : ProperSpace (v.adicCompletion k) := (lcF k v).1
  have Lc := lcF2 k v μ hμ
  have := hν.prob
  obtain ⟨c, c0, hmap⟩ := (ibor (v.adicCompletion k) μ (KO v) (TsF _) Lc n).2 ν hν
  refine ⟨c, c0, fun H hH hI => ?_⟩
  exact pure (Measure.pi fun _ : Tri n => μ) ν (muM μ n n) (fun x => of.symm (tri x.1 * x.2.val)) GeneralLinearForms.Proofs₂.PrincipalSeriesZetaIntegral.meas_map
    (fun b => ∏ i : Fin n, ‖b (dgT i)‖ ^ i.val)
    (Continuous.measurable (continuous_finsetProd _ fun _ _ => (continuous_norm.comp (continuous_apply _)).pow _))
    (fun b => Finset.prod_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _) c c0 hmap H hH hI

end GeneralLinearForms.Proofs₂.TateBorelIntegration
