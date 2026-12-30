import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.TestFunctions.SmoothedForm
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GaugeFunctions.TransposeInverse

open Complex RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.DualLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanConverse

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → LevelOfDualFunction := by
  intro hb hc k _ _ n M v hv y g hy
  show v (transposeInverse₃ (g * y)) = v (transposeInverse₃ g)
  rw [GeneralLinearForms.Proofs₂.WhittakerTypeTransposeInverse.transposeInv_mul₂]
  exact hv _ _ (GeneralLinearForms.Proofs₂.SmoothedTranslates.near_inverseTranspose hb hc hy)

end GeneralLinearForms.Proofs₂.DualLevel
