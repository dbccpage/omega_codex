import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.PadicFourierExpansion.FourierExpansion

namespace AbsoluteGrothendieck.SecondMomentDistributions.D
example (p : ℕ) [Fact p.Prime] : D1_Cut p := d_D1_thm
example (p : ℕ) [Fact p.Prime] : AddCharIntegerKernelFacts p := addCharIntegerKernelFacts_holds
example (p : ℕ) [Fact p.Prime] : TopologicalExistenceClaim p := existsClopenIndicator_holds
example (p : ℕ) [Fact p.Prime] : LocallyConstantHasLevel p := locallyConstantHasLevel_holds
example (p : ℕ) [Fact p.Prime] : D2_Cut p := d_D2_thm
example (p : ℕ) [Fact p.Prime] : ExistsLevelCharacters p := existsLevelCharacters_holds
example (p : ℕ) [Fact p.Prime] : LevelFourierExpansion p := levelFourierExpansion_holds
example (p : ℕ) [Fact p.Prime] : OrderTwoGrowthRestriction p := orderTwoGrowthRestriction_holds
example (p : ℕ) [Fact p.Prime] : RationalValuesRestriction p := rationalValuesRestriction_holds
example (p : ℕ) [Fact p.Prime] : FourierBoundCellRestriction p := fourierBoundCellRestriction_holds
example (p : ℕ) [Fact p.Prime] : InvarianceRestriction p := invarianceRestriction_holds
example (p : ℕ) [Fact p.Prime] : OrderTwoGrowthPushforward p := orderTwoGrowthPushforward_holds
example (p : ℕ) [Fact p.Prime] : FourierBoundPushforward p := fourierBoundPushforward_holds
example (p : ℕ) [Fact p.Prime] : LocalProperty p := vanishingOfLocalVanishing_holds
example (p : ℕ) [Fact p.Prime] : VanishingOfCellVanishing p := vanishing_of_cell_vanishing
example (p : ℕ) [Fact p.Prime] : BoundFromIndicatorBound p := boundFromIndicatorBound_holds
end AbsoluteGrothendieck.SecondMomentDistributions.D
