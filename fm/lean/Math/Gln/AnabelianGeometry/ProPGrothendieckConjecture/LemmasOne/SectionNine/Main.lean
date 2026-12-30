import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionNine.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionNine.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionFive.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionTwo.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionTwo.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionThree.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionOne.Part09

namespace ProPGrothendieck.ProPGrothendieckLemmas.L
theorem l7_all : ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S.L7 := l7_of ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.t4_holds
theorem l8_pre (pk : ProPGrothendieck.ProPGrothendieckLemmas.FewLogarithmsOnPart) (fl : TargetLatticeFillsBound) : ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S.L8 := l8_of (fun bj i1 _ _ h ct => sectionNine_lemma11 bj i1 h ct) (fun c _ _ _ e h z o v => sectionNine_lemma13 c e h z o v) (fy_of lo_holds) fl (q8_pre (en_of pk sectionFive_lemma1 torsionRankAndQuaternionAction_holds up_holds p0_all))
end ProPGrothendieck.ProPGrothendieckLemmas.L
