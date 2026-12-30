import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaQuotients.Reduction
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaQuotients.Part01
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaQuotients.Part02

noncomputable section

namespace PadicSections.G.ThetaVarieties

theorem thetaFunctionFirstStatement_of_quadraticProductRelation : QuadraticProductRelation → C0 → ThetaFunctionFirstStatement := fun hQz hC0 =>
  PadicSections.G.Reduction₂.realQuadraticModularity_of_latticeInvariance PadicSections.G.ThetaQuotientsPart01.hk2 PadicSections.G.ThetaQuotientsPart02.thetaQuotient_lambda_holds hQz hC0

end PadicSections.G.ThetaVarieties
