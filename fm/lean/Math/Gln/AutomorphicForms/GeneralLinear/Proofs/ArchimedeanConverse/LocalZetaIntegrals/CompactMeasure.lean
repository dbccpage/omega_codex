import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.ReducedGammaFactors
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.IwasawaDecomposition

namespace GeneralLinearForms.Proofs₂.ZetaIntegralCompactMeasure
open GeneralLinearForms.ArchimedeanConverse

theorem main : ArchimedeanRankinSelberg.ExistsUnitaryProbabilityMeasure → UnitaryHaarProbabilityExists := fun h 𝕜 _ _ _ n => h 𝕜 n

end GeneralLinearForms.Proofs₂.ZetaIntegralCompactMeasure
