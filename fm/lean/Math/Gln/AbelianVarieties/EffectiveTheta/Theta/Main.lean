import Gln.AbelianVarieties.EffectiveTheta.Descent.ThetaConstants
import Gln.AbelianVarieties.EffectiveTheta.Equations.Main
import Gln.AbelianVarieties.EffectiveTheta.Tangent.Main
import Gln.AbelianVarieties.EffectiveTheta.Theta.Assembly
import Gln.AbelianVarieties.EffectiveTheta.Torsion.Dense
import Gln.AbelianVarieties.EffectiveTheta.Torsion.TangentKernel
import Gln.AbelianVarieties.EffectiveTheta.Torsion.Rational

namespace ThetaBound

theorem statement : Statement :=
  statement_of computable_equationBound tangentBoundEff tangentKernel torsionRational torsionDense
    (equations_of tangentKernel torsionRational torsionDense) descent

end ThetaBound
