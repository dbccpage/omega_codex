import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondencePeriods.PeriodsOfMaps
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondencePeriods.IndependenceOfLift
noncomputable section
namespace PadicSections.G.LocalCurveModels

theorem torsionMapIsCorrespondence_of_periodPairingRank (hB : PatchingGivesCorrespondence) (hHz : GapPartIndependentOfLift) (hR : PeriodPairingRankBound) (hL0 : LogVanishesOnLevelZeroTorsion)
    (hO1 : O1) (hO3 : O3) (hO4 : O4) (hO5 : O5) (hO6 : O6) (hH1 : H1) (hD2 : D2) : TorsionMapIsCorrespondence :=
  torsionMapIsCorrespondence_of_patching hB (existsTermsWithVanishingSum_of_termSumInvariance hO1 hO5 hO6 (LtL_OPl_C_of hO3 hO4 hD2 (periodPairingDetectsGapPart_of_selfMap hO6 hHz (selfMapPeriodPairing_of_rankBound hR hL0 hH1 hD2))))

end PadicSections.G.LocalCurveModels
