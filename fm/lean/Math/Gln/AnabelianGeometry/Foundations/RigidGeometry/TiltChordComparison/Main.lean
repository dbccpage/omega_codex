import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltChordComparison.Part01
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem tilt_coverMap_eq_chordMap (hN1 : N1) (hN2 : N2) (hG0 : G0) (hL0 : L0) (hL2 : L2) (hG1 : G1) : CoverMapIsTiltChordMap :=
  coverMapIsTiltChordMap_of_agreement hN2 (tiltChordAgreement_of_flatCoefficients (tiltMapFlatCoefficients_holds hN1) (tiltChord_point_comparison_of hG0 hL0 hL2 hG1 hN1))

theorem tiltCoverMapIsPullback_of_chordMap (hP : ChordMapOnCovers) (hN1 : N1) (hN2 : N2) (hG0 : G0) (hL0 : L0) (hL2 : L2) (hG1 : G1)
    (hMb : ChordMapIsPullback) : TiltCoverMapIsPullback :=
  tilt_chord_comparison_of_parts hP tiltSeriesChordHypotheses_holds (tilt_coverMap_eq_chordMap hN1 hN2 hG0 hL0 hL2 hG1) hMb

end PadicSections.G.LocalCurveModels
