import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.FibreDerivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.FiniteRankSen
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.EvaluationEquivariant

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.B

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem evalEquivariantAtTorsion_holds : evalEquivariantAtTorsion p := evalEquivariantAtTorsion_proof

theorem finite_rank_sen_holds : finiteRankSenDerivative p := finite_rank_sen_derivative p

theorem senMatrix_at_torsion_point : senMatrixAtTorsionPoint p := senMatrix_at_torsion_of_finite_rank p (finite_rank_sen_holds p) (evalEquivariantAtTorsion_holds p)

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.B
