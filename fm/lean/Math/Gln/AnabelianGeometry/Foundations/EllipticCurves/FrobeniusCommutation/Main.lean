import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.Part01
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem coverMapCommutesFrobenius_of (hN1 : N1) (hN2 : N2) (hW1 : W1) (hG1 : G1) : CoverMapCommutesFrobenius :=
  frobenius_commutation_of_agreement hN2 (frobeniusAgreement_of_coefficientPower (frobeniusCoefficientPower_holds hN1)
    (frobenius_on_points_of_approxPowerPoint hN1 hW1 (frobeniusAtApproxPowerPoint_of hN1 (pointsAtApproxPower_of hG1) (chordUnitPowerTransport_of_unitCriterion (unit_criterion_of hN1)))))

end PadicSections.G.LocalCurveModels
