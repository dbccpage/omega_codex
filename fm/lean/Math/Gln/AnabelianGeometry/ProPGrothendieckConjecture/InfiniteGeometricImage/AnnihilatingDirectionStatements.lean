import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OrthogonalPairStatements

namespace ProPGrothendieck.SO.U
open ProPGrothendieck.VirtuallySolubleAction (Pt ProjectorPolarDivisors)
def G1' : Prop := ForallNondegenerateOpen fun p _ _ G U => ∀ F, IsVertexSubgroup G F → ∀ S ∈ ProjectorPolarDivisors (VertexPerpFamily F U), ∀ l : U →* Multiplicative ℤ_[p], Continuous l → F.subgroupOf U ≤ l.ker → ∀ s : Pt p U, Continuous s → l.ker ≤ s.ker → ∀ ψ ∈ S, ψ * s ∈ S
def OfX2 : Prop := VirtuallySolubleAction.SectionsFoxVectorsFibres ∧ VirtuallySolubleAction.PrimitivesFromValuesAndPairing ∧ VirtuallySolubleAction.SaturatedFamilies₂ ∧ VirtuallySolubleAction.BoundedFunctionRingProperties ∧ VirtuallySolubleAction.RisingFamiliesPersist ∧ DualsAreNorms → K0 → V3 → V4 → E4 → G1' ∧ (G1' → G2 → E5)
end ProPGrothendieck.SO.U
