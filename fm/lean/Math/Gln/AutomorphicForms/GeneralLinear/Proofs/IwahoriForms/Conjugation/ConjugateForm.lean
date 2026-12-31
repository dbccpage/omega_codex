import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TranslateSpanFunctional
import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeriesConvergence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriConjugateForm
open GeneralLinearForms.IwahoriForms GeneralLinearForms.SatakeSystemBackground

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → ConjugateIsCuspForm := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k _ _ n φ h
  refine ⟨continuous_conj.comp h.cont, fun γ g => by rw [h.inv], fun z => ?_, ?_, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := h.cen z
    exact ⟨conj c, fun g => by rw [hc, map_mul]⟩
  · obtain ⟨C, hC⟩ := h.bdd
    exact ⟨C, fun g => by rw [Complex.norm_conj]; exact hC g⟩
  · intro i h0 h1 μ _ D hD g
    rw [integral_conj, h.cusp i h0 h1 μ D hD g, map_zero]
  · intro h0
    apply h.ne
    funext g
    have := congrFun h0 g
    simpa using this

end GeneralLinearForms.Proofs₂.IwahoriConjugateForm
