import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreLift.Reduction
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.Main
import Gln.AnabelianGeometry.Foundations.EllipticCurves.GenericTranslation.Part01
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.Main
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltChordComparison.Main
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ChordDivisor.Main
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltChordComparison.CoefficientMap
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ChordDivisor.Part02
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscPoints.Main

namespace PadicSections.G.LocalCurveModels

theorem legendreLift_pullback_of_hypotheses (hM2 : M2) (hAx : PadicSections.G.SectionDatumSenTheory.AxLemma₄) (hN1 : N1) (hN2 : N2) (hN4 : N4)
    (hW1 : W1) (hG0 : G0) (hG1 : G1) (hL0 : L0) (hL2 : L2) (hE1 : E1) (hE3 : E3) (hX1 : X1) :
    U2 :=
  have hP : ChordMapOnCovers := chord_map_of_two_translations exists_generic_translation
  legendreLift_pullback_of_chord_frobenius_tilt hM2 hAx hN2 hN4 hP (coverMapCommutesFrobenius_of hN1 hN2 hW1 hG1)
    (tiltCoverMapIsPullback_of_chordMap hP hN1 hN2 hG0 hL0 hL2 hG1
      (chord_pullback_comparison_of_curve_side tiltSeriesChordHypotheses_holds (chordZerosGivePullback_of hE1 hE3 hX1 local_series_lemma_mu_holds)))

end PadicSections.G.LocalCurveModels
