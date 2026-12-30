import Gln.AutomorphicForms.GeneralLinear.Background.SatakeExponents
import Gln.AutomorphicForms.GeneralLinear.Background.HalfIntegralExponents
import Gln.AutomorphicForms.GeneralLinear.Background.AdditiveArchimedeanExponents

open NumberField RamanujanSelberg

namespace GeneralLinearForms.SatakeSystemBackground

def ExponentsAdd : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], AdditiveExponentsAtInfinity F

end GeneralLinearForms.SatakeSystemBackground
