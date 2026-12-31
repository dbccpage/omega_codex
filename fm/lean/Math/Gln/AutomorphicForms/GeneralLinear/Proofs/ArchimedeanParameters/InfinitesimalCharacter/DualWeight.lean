import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.DualVector
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerFunctions.Dual

namespace GeneralLinearForms.Proofs₂.DualWeightInfinitesimalCharacter
open GeneralLinearForms.ArchimedeanParameters

theorem main : ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → DualWhittakerFunctionGrowth := fun _ _ _ _ _ _ h => GeneralLinearForms.Proofs₂.TransposeInverseDuality.wt_dual h

end GeneralLinearForms.Proofs₂.DualWeightInfinitesimalCharacter
