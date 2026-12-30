import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.WeightAndWalls
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.WeightsExist

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

variable (p : ℕ) [Fact p.Prime]

theorem exists_line_log_coboundary : lineExistence p := lineExistence_of_weights p (crossedHom_quotient_has_weights p)

theorem lineFactor_mul_eq_chi_pow_weight : lineFactorWeightMul p := lineFactorWeightMul_of_weights p (crossedHom_quotient_has_weights p)

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
