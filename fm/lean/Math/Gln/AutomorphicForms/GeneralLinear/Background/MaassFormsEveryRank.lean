import Gln.AutomorphicForms.GeneralLinear.Background.BoundsEveryFinitePlace
import Gln.AutomorphicForms.GeneralLinear.Background.ClassicalHeckeOperators
import Gln.AutomorphicForms.GeneralLinear.Background.ClassicalLaplacian
import Gln.AutomorphicForms.GeneralLinear.Background.Defs
import Gln.AutomorphicForms.GeneralLinear.Background.SolubleTowerFamilies
import Gln.AutomorphicForms.GeneralLinear.Background.QuadraticSymbol
import Gln.AutomorphicForms.GeneralLinear.Background.NonEigenformCuspForms

open NumberField IsDedekindDomain Filter RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.SatakeSystemBackground

def ClU : Prop := ClassicalForms.ClOf HalfIntegralExponents (ClassicalForms.ImpliesPurelyImaginary fun n _ => TemperedAlmostEverywhereInRank ℚ n) ∧ ClassicalForms.LapGe HalfIntegralExponents (TemperedAlmostEverywhereInRank ℚ) ∧ ClassicalForms.ClRamOf LiftsAndProducts fun n _ => TemperedAlmostEverywhereInRank ℚ n

end GeneralLinearForms.SatakeSystemBackground
