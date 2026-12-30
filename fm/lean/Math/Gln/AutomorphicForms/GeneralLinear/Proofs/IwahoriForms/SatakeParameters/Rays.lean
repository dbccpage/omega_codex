import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TranslateSpanLemmas
import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeriesConvergence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriSatakeRays
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → RayDependsOnClassOnly := by
  intro hq hq3 hsatU hbas hcmp hpsi hcusp hchar hmat hunim hcos hiwa hwl hco1 hco2 hlc hlc2 hlevj hclsp hclX hclA hipT k _ _ _ v f g z hS hR
  haveI := (hq k).2.1
  obtain ⟨w, a, h1, h2⟩ := hS.exists
  have hn : f.n = g.n := by rw [← h1.1, h2.1]
  obtain ⟨n, pos, φf, hf⟩ := f
  obtain ⟨n', pos', φg, hg⟩ := g
  simp only at hn
  subst hn
  obtain ⟨hz, φ, ⟨hc, hSg, hM⟩, h3, h4⟩ := hR
  refine ⟨hz, φ, ⟨hc, ?_, hM⟩, h3, h4⟩
  filter_upwards [hS, hSg] with u ⟨a, x1, x2⟩ ⟨a', x3, x4⟩
  have : a = a' := hsatU k ⟨n, pos', φg, hg⟩ u a a' x2 x3
  exact ⟨a, x1, this ▸ x4⟩

end GeneralLinearForms.Proofs₂.IwahoriSatakeRays
