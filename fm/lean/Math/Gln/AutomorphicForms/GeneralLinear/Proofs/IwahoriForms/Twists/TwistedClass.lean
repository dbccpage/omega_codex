import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ScalarTranslation
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriTwistedClass
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → TwistIsCuspForm → HeckeCharacterAlmostUnramified → TwistMapsClassToClass := by
  intro hq hq3 hsatU hbas hcmp hpsi hcusp hchar hmat hunim hcos hiwa hwl hco1 hco2 hlc hlc2 hlevj hclsp hclX hclA hipT htwF hchU k _ _ n pos φ₀ φ₁ h₀ h₁ θ φ hθ hTw hCl
  obtain ⟨hc, hS, M, hMd, hLev⟩ := hCl
  obtain ⟨M₂, hMd₂, hLev₂⟩ := (hchU k θ hθ).2 n
  refine ⟨(htwF k n φ θ hθ).1 hc, ?_, M * M₂, ⟨?_, ?_, fun u hu => absurd (Set.mem_univ u) hu⟩, fun y g hy => ?_⟩
  · filter_upwards [hTw, hS] with u ⟨a, e, x1, x2, x3⟩ ⟨a', y1, y2⟩
    have : a = a' := hsatU k ⟨n, pos, φ₀, h₀⟩ u a a' x1 y1
    exact ⟨_, x3, (htwF k n φ θ hθ).2 u a e (this ▸ y2) x2⟩
  · rw [Units.val_mul, map_mul, hMd.1, hMd₂.1, one_mul]
  · intro u
    rw [Units.val_mul, map_mul, norm_mul]
    exact mul_le_one₀ (hMd.2.1 u) (norm_nonneg _) (hMd₂.2.1 u)
  · have hy1 : Near Set.univ 0 M y := ⟨hy.1, hy.2.1, fun u => ⟨(hy.2.2 u).1, fun a b => ((hy.2.2 u).2 a b).trans (by
      rw [Units.val_mul, map_mul, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hMd₂.2.1 u))⟩⟩
    have hy2 : Near Set.univ 0 M₂ y := ⟨hy.1, hy.2.1, fun u => ⟨(hy.2.2 u).1, fun a b => ((hy.2.2 u).2 a b).trans (by
      rw [Units.val_mul, map_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hMd.2.1 u))⟩⟩
    show φ (g * y) * θ (Matrix.GeneralLinearGroup.det (g * y)) = φ g * θ (Matrix.GeneralLinearGroup.det g)
    have e2 : θ (Matrix.GeneralLinearGroup.det (g * y)) = θ (Matrix.GeneralLinearGroup.det g) := hLev₂ y g hy2
    rw [hLev y g hy1, e2]

end GeneralLinearForms.Proofs₂.IwahoriTwistedClass
