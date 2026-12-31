import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Preliminaries
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionNine.Assembly
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part06.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part06.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part06.Part05

namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
theorem g_head : CurveAtEachPlace.MotivesGiveCurveAtPlaces ∧ Z.MotivesGiveCurveAllTypes ∧ Z.GenusTwoMembersExist ∧ Z.MarkedMotivesCurveAtPlaces ∧ Z.ClosedMotivesTowerGiveCurve :=
  have h := g_pre ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S.j2_holds ProPGrothendieck.ProPGrothendieckLemmas.L.l7_all ProPGrothendieck.ProPGrothendieckLemmas.L.l8_all
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1 ProPGrothendieck.CurveTowers.W.part06_lemma1.1, h.2.2.2.2 ProPGrothendieck.CurveTowers.V.cw_head.1 ProPGrothendieck.CurveTowers.X.cx_head.1⟩
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
