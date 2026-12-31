import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.PoissonSummation.LevelCoefficient
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.PoissonSummation.ProductIntegral

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoissonLeftSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SpinorDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → ConverseTheoremPreliminaries.SliceMeasureIntegration → ClassAdmissibility.ClassInnerProductProperties → ElementAtInfinityEqProductOfParts → HaarIntegralOfPartsAtInfinity → ArchimedeanZetaFactorIntegral := by
  intro hb hc hl hs _ hpj hbr k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 T hμ _ hCS
  obtain ⟨c₀, h0, H⟩ := hbr k 𝕜 μ ι A f.n M hμ
  refine ⟨c₀, h0, fun Ψ hΨ φ hφ s w hw => ?_⟩
  unfold LocalZetaFunction.A0
  refine GeneralLinearForms.Proofs₂.ProductIntegral.core hb hc hl μ A M c₀ (fun F hF => (H F hF).2) Ψ hΨ _ (GeneralLinearForms.Proofs₂.LevelMatrixCoefficient.continuous_inner_translate hs f.pos A φ φ) s w hw _ fun y hy => ?_
  rw [GeneralLinearForms.Proofs₂.ProductIntegral.bT_vec_ginf_eq_prod, GeneralLinearForms.Proofs₂.LevelMatrixCoefficient.matrix_coeff_eq_inner_infinite_part hpj (hc k f.n) A (hCS.2 φ hφ).2.1 hy]

end GeneralLinearForms.Proofs₂.PoissonLeftSide
