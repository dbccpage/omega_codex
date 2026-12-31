import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TrivialCharacters
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.Newforms.IntegralRootGroup
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriDeepAdmissibility
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → WhittakerRays.LevelVectorsFiniteDimensional → St_vPt := by
  intro hq hq3 hsatU hbas hcmp hpsi hcusp hchar hmat hunim hcos hiwa hwl hco1 hco2 hlc hlc2 hlevj hclsp hclX hclA hipT hadm1 k _ _ _ _ v f φ t hCl
  obtain ⟨M, -, hM, -⟩ := GeneralLinearForms.Proofs₂.NewformConstruction.idele_full (hbas k) v t
  have hfd := hadm1 k f φ {v} M hCl
  have e : {ψ | ψ ∈ spn {v} φ ∧ LocalZetaFunction.HasLevelAlong v (finitePlaceEmbedding v) t.val ψ} = {ψ | ψ ∈ spn {v} φ ∧ Lev (↑({v} : Finset (Pl k))) M ψ} := by
    ext ψ
    simp only [Set.mem_setOf_eq]
    rw [Finset.coe_singleton, hlevj k v f.n M ψ, hM]
  rw [e]; exact hfd

end GeneralLinearForms.Proofs₂.IwahoriDeepAdmissibility
