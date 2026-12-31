import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Part07
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalGauge.Part05

namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem rat_closed (l : BaseFacts) (a : WeierstrassCoordinateProperties) (b : ModularLambdaProperties) (c : PillowcaseMapIsQuotient) (o : UniformizationPathLifting) (e : UniformizationStatementA) (k : ForgetTransportLiftCompatibility) (w : IteratedPathPower) (j : SectionsOverOpenSubgroups)
    (t : UniformizationStatementB) : TeichmullerRationalClause :=
  rat_of a b c o e (uniformization_closed l k w j t) (RationalGauge.rg_of_lib l)

end PadicSections.GrothendieckTeichmullerTheory.R
