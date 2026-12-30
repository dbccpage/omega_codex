import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.EigenRelation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.RingDerivative

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

variable (p : ℕ) [Fact p.Prime]

theorem CuspB_of3 (hF0 : foxMatrixAtZero p) (hLeib : senOperatorLeibniz p)
    (hAsm : eigenvectorRelationOfLeibniz p) : eigenvectorLogDerivationEq p :=
  CuspB_of p hF0 (ringDerivativeEqLogDerivation_of_leibniz p hLeib) hLeib hAsm

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
