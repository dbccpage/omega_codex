import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Degenerate
import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Nondegenerate
import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.NoPeriodicPro2Element
import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Vertices
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.CompatibleLayers
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.BaseChange
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.Conditional
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.HodgeTateConditions
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.HodgeTateDeterminant

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts

theorem nodalOfDegenerate (periodic : PeriodicOfDegenerate) (balanced : Strong.BalancedOfWeightOne) :
    NodalOfDegenerate :=
  nodalOfDegenerate_of periodic (keptOfDegenerate periodic) <|
    vertexNormalizers_of rigidity periodicOfKept (periodicCyclotomic_of cuspsCyclotomic)
      Strong.conversion Strong.determinantWeight balanced

theorem finiteOrbits (weights : Step.WeightsOfCurve) (compatible : Step.CompatibleOfCurve) :
    FiniteOrbits :=
  finiteOrbits_of rigidity periodicOfKept primaryPeriodic noPeriodicOdd
    (noPeriodicTwo_of weights fun K _ _ X hX M Y V =>
      mt Strong.hasFiniteConstituent_of_hasCoinvariants
        ((compatible K X hX M).not_hasFiniteConstituent Y V)) baseChange

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
