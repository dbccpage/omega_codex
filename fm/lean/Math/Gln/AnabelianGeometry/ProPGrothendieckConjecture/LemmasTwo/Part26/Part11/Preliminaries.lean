import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Combination
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part29
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part30
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part32
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part31
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part33
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part21
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part20
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part10

namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
theorem k_g0 (gs : FixedClassesGiveGoodModel) : G0 := g0_of tt_holds (fixed_class_statement_of_previous t1e_sq_holds) gs extensionAuxiliaryStatement_holds
theorem k_lc (na : CurveAtEachPlace.Z.MotivesGiveCurveAllTypes) : LC := lc_of na extensionWeights_holds proPQuotientStatement_holds
theorem co_pre (c1 : C1) (na : CurveAtEachPlace.Z.MotivesGiveCurveAllTypes) (gs : FixedClassesGiveGoodModel) : CriterionWithoutLocalClause := co_of c1 (k_lc na) (lo_of t1e_sq_holds) (unramified_statement_of_unramified_almost_everywhere uniformApprox_holds) inertiaActionStatement_holds (k_g0 gs) no_holds necessityAuxiliaryStatement_holds
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
