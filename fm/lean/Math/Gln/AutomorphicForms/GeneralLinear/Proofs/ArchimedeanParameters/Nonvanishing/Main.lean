import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.OpenCellSections

namespace GeneralLinearForms.Proofs₂.NonvanishingMain
open GeneralLinearForms.ArchimedeanParameters

theorem main : WhittakerAtOneNonvanishing → ArchimedeanParameters.St_nz := fun h 𝕜 _ _ _ μ hμ n c L hc _ => h 𝕜 μ hμ n c L hc

end GeneralLinearForms.Proofs₂.NonvanishingMain
