import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.StuffleRelation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.ProjectorKernelDimension.FreeBasis


namespace AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions
  AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable (p)

theorem derivSymmetricPart_holds_atEveryPrime : DerivSymmetricPartAtEveryPrime p := by
  intro H0 V _ _ _ _ _ _ ρ g m α β x e μ A Θ hG
  obtain ⟨hP, hμ, hA, hΘ⟩ := hG
  exact derivative_symmetric_part_eq p (AbsoluteGrothendieck.MagnusFoxCusps.ExistsTypeProjector.surface_generators_free_basis_atEveryPrime p H0 V ρ g m α β x e hP) hμ hA hΘ

end

end AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities
