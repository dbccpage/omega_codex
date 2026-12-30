import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.WeightEndomorphism.Existence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.WeightEndomorphism.LevelIndependence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Main

namespace AbsoluteGrothendieck.SecondMomentModules
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem M_of_cuts (hT1 : T1_Cut p) (hT2 : T2_Cut p) (hT3 : T3_Cut p) (hT4 : T4_Cut p)
    (hO2F : FreeSubgroupKillingPolynomial p) (hO2S : SurfaceSubgroupKillingPolynomial p) (hAF : FreeSubgroupTraceBound p) (hAS : SurfaceSubgroupTraceBound p) : ProPTraceVanishing p :=
  proPTraceVanishing_of_distribution_properties p (picardReductionImplication_holds p) (presentationImpAbelianFree_holds p) (HQ1_thm p) hT1 hT2 hT3 hT4 hO2F hO2S hAF hAS

theorem MFree_of_cuts (hT1 : T1_Cut p) (hT2 : T2_Cut p) (hT3 : T3_Cut p) (hT4 : T4_Cut p)
    (hO2F : FreeSubgroupKillingPolynomial p) (hAF : FreeSubgroupTraceBound p) : FreeOpenSubgroupsTraceVanishing p :=
  MFree_of p (picardReductionImplication_holds p) (presentationImpAbelianFree_holds p) (HQ1_thm p) hT1 hT2 hT3 hT4 hO2F hAF

end
end AbsoluteGrothendieck.SecondMomentModules
