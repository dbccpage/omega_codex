import Gln.GaussianModel.Ramanujan.Statement
import Gln.AutomorphicForms.GeneralLinear.Background.TemperednessCorollaries
import Gln.AutomorphicForms.GeneralLinear.Background.MaassFormsEveryRank
import Gln.AutomorphicForms.GeneralLinear.Background.TracePolynomialDensity
import Gln.AutomorphicForms.GeneralLinear.Background.SphericalTemperedParameters
import Gln.AutomorphicForms.GeneralLinear.Background.ExponentsFromTransfers

namespace GeneralLinearForms.Main

def Bridge : Prop := (∀ n, RamanujanBound.Statement.Ramanujan n) → All

end GeneralLinearForms.Main
