import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.OpenCellSections
import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.BruhatCellSections

namespace GeneralLinearForms.Proofs₂.ParameterBigCell
open GeneralLinearForms.ArchimedeanParameters

theorem main : JacquetFunctionals.St_big1 → St_cell := fun h 𝕜 _ n L F h1 h2 => h 𝕜 n L F ⟨h1, h2⟩

end GeneralLinearForms.Proofs₂.ParameterBigCell
