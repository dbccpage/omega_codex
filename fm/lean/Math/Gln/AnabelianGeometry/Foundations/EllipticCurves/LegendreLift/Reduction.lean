import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreLift.TailProducts
noncomputable section
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

theorem legendreLiftExists_of (hM2 : M2) (hAx : AxLemma₄) : LegendreLiftExists :=
  legendreLiftExists_of_expansions (expansionsNearlyOnCurve_of hM2 hAx) (expansionPoleOrders_of hM2 hAx)

theorem legendreLift_pullback_of_chord_frobenius_tilt (hM2 : M2) (hAx : AxLemma₄) (hN2 : N2) (hN4 : N4) (hP : ChordMapOnCovers) (hF : CoverMapCommutesFrobenius)
    (hM : TiltCoverMapIsPullback) : U2 :=
  legendreLift_pullback_of_steps (legendreLiftExists_of hM2 hAx) hP hF hM hN2 hN4

end PadicSections.G.LocalCurveModels
