import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InverseLimit.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InverseLimit.CompactGroupIsomorphism

namespace PadicSections
namespace G
namespace QuotientIsoLiftProof

theorem v3_holds : PadicSections.G.InverseLimitStatements.LimitIsomorphismStatement := by
  intro G G' _ _ _ _ _ _ _ _ _ _ H H' _ _ pr pr' pi pi' e hs hs' hk hk' hc hc' hi hi' he
  exact PadicSections.G.ProfiniteHomLift.v3_gen G G' H H' pr pr' pi pi' e hs hs' hk hk' hc hc' hi hi' he

end QuotientIsoLiftProof
end G
end PadicSections
