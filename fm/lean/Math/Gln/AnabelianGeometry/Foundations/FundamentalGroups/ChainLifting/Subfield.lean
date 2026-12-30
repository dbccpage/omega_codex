import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainLifting.MoebiusCoordinate
import Gln.AnabelianGeometry.Foundations.Valuations.GaussRing.ResidueRational

namespace PadicSections
namespace G

theorem ratFuncMemResidueRange_holds : RatFuncMemResidueRange := by
  intro K _ l n a u P q
  obtain ⟨N, hN⟩ := Polynomial.map_surjective (IsLocalRing.residue u) IsLocalRing.residue_surjective q.num
  obtain ⟨D, hD⟩ := Polynomial.map_surjective (IsLocalRing.residue u) IsLocalRing.residue_surjective q.denom
  refine ⟨IsLocalRing.residue P.w (GaussResidueInRatFunc.phi P N) / IsLocalRing.residue P.w (GaussResidueInRatFunc.phi P D), ?_⟩
  rw [map_div₀, GaussResidueInRatFunc.j_phi, GaussResidueInRatFunc.j_phi, hN, hD, ← map_div₀, RatFunc.num_div_denom]

end G
end PadicSections
