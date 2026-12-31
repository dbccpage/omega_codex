import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.FromFactorisation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.Part02
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.PolarFunction
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.SeriesLemma
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.Norms
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalFactorisation.ShiftedProducts
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalFactorisation.Main
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalFactorisation.ValueOnDisc
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

theorem abel_for_disc_divisors_of_series (hN : N1) (hL3 : L3) (hW1 : W1) (hF0 : FunctionOfPositiveRelationMu) (hAf : FinitePartPositiveDivisor) (hLoc : LocalSeriesLemmaMu) (hSd : VanishingOrderDivisibility) :
    AbelForDiscDivisors :=
  abel_for_disc_divisors_of hN hL3 (abelFactorisation_of_finitePartPositiveDivisor hN hL3 (positiveComplementSeries_of_function hW1 hN hF0) hAf
    (discDivisorFactorisation_of_single discFactorisationAssembly_holds (singleDiscFactorisation_of_vanishingOrderDivisibility hLoc hSd (discPointsDistinctPlaces_of_distinctDiscs hLoc distinct_discs_distinct_places_holds))) (discSeriesAlgebra_of_local hLoc) (scalingNearUnitConstant_of_hypotheses hL3))
end PadicSections.G.LocalCurveModels
