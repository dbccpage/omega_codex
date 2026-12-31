import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.ThreeFormsVanishing.LocalVanishing

namespace AbsoluteGrothendieck.SecondMomentDistributions.ThreeFormsVanishing
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem lt_L3_of (hD1 : D1_Cut p) (hD2L : LocallyConstantHasLevel p) (hD3 : LevelFourierExpansion p) (hD3C : ExistsLevelCharacters p)
    (hD4F : FourierBoundCellRestriction p) (hD5O : OrderTwoGrowthPushforward p) (hIND : TopologicalExistenceClaim p) (hLOC : LocalProperty p)
    (hcellVanishing : VanishingOfCellVanishing p) (hU1 : U1_Cut p) (hU2 : U2_Cut p) (hSEP : SeparationProperty p) (hOB : LatticeOrbitBound p)
    (hpermOrbitBound : CommutingPermOrbitSumBound p) (hSP : StationaryPhaseFourierBound p) (hW : W_Cut p) : VanishingOfOrderTwoGrowth p :=
  lt_g_L3_of p
    (localThreeFormsVanishing_of p (lt_L3coreE_of p hD1 hD2L hD3 hD3C hU1 hU2 hSEP hOB hpermOrbitBound hSP hW)
      (lt_g_PhiPow_thm p) hU1 hD3C hD4F hD5O hIND) hLOC hcellVanishing

end
end AbsoluteGrothendieck.SecondMomentDistributions.ThreeFormsVanishing
