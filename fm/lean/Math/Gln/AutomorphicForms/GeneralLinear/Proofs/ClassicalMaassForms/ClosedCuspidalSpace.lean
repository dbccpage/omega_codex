import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.EigenformAdelic
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SpectralTheory.HeckeStability

noncomputable section
namespace GeneralLinearForms.Proofs₂.ClosedCuspidalSpace
open GeneralLinearForms.ClassicalMaassForms

theorem main : AdelicAnalysis.St_cmp → AdelicAnalysis.St_avg → ReductionTheory.St_mat → SmoothVectors₃.AllRightTranslationProperties → St_Evm := by
  intro _ ha _ _ k _ _ _ n M
  exact GeneralLinearForms.Proofs₂.ConvolutionSpectralDecomposition.linear_levelSubspace_condition ha M

end GeneralLinearForms.Proofs₂.ClosedCuspidalSpace
