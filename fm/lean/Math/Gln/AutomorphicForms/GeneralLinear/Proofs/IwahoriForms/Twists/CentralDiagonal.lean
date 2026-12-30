import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ScalarTranslation
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ConstantTerms.UniformizerIdele
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriCentralDiagonal
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity

theorem scalar_partialDiagonal_mul_comm {A : Type} [CommRing A] {n : ℕ} (t : Aˣ) (x : GL (Fin n) A) : (blockScalarDiagonal n t : GL (Fin n) A) * x = x * blockScalarDiagonal n t := by
  have h : ((blockScalarDiagonal n t : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) = (t : A) • 1 := by
    show Matrix.diagonal (fun a : Fin n => if a.val < n then (t : A) else 1) = _
    rw [Matrix.smul_one_eq_diagonal]
    congr 1; funext a; rw [if_pos a.isLt]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, h]; simp

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → ScalarTranslationCentralCharacter := by
  intro hq hq3 hsatU hbas hcmp hpsi hcusp hchar hmat hunim hcos hiwa hwl hco1 hco2 hlc hlc2 hlevj hclsp hclX hclA hipT k _ _ v n φ η descentField1 x y
  rw [← GeneralLinearForms.GodementJacquet.ConstantTermTranslateSpan.dia_zu_eq_jFin_dia v x n n, ← scalar_partialDiagonal_mul_comm, descentField1]
  rfl

end GeneralLinearForms.Proofs₂.IwahoriCentralDiagonal
