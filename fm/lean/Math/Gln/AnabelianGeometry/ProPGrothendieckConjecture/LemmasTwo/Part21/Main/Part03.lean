import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part21.Main.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart12.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart12.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart12.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart12.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart11.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart11.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart14.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart13.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart13.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart15.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart13.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart14.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart13.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart11.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.SectionOne.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.SectionOne.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart12.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart15.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part25.Lemmas.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part25.Lemmas.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part25.Lemmas.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part25.Lemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart11.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart15.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart14.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part25.Lemmas.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part22.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part22.Lemmas.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part21.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part06.Part07

namespace ProPGrothendieck.MotivicMarkedExtensions
namespace G
theorem main_lemma1 (tu : RatioOftenRootOfUnity) (nm : LocalGroupNonscalarOnTripod) (lg : S.LG') (gt : CurveTowers.T.GenusOneTheorem) (rc : IR.SingleIrreducibleLayer.WeightedBaseCurveCase) : MotivesAndWeightsGiveCurveOfGenus 1 :=
  have ks := linePreservedNearOne_of sh_holds S.second_aux_extension_statement_holds S.twoPieceStatement_holds auxiliary_assertion_of (k1_of (S.local_aux_statement_of_previous lg) S.tt_holds metabelianQuotients_of₂)
  genusClaim_one_of_lemmas sq_holds lq_holds (localDataTransfer_of sh_holds) lm_holds c0_of c1_of senTheoryCharts_holds₂ local_curve_over_fixed_field_of (markedExtension_of tu (pi_of rc) nm (e1_of local_action_shape_holds twoKummerClasses_holds (severalTripodsClaim_of_lemmas id_of k0_of ks))) (fourthTripodClaim_of_lemmas tu twoKummerClasses_holds (pi_of rc) (singleTripodScalar_of id_of k0_of ks (secondTripodClaim_of_lemmas tu nm))) gt
end G
theorem nk_one : MotivesAndWeightsGiveCurveOfGenus 1 := G.main_lemma1 G.ratioOftenRootOfUnity_holds (G.localGroupNonscalarOnTripod_of G.k0_of) (AbsoluteGenusZero.N.motivic_marked_statement_of_third_statement S.t3_holds) CurveTowers.T.gt_holds rc_holds
theorem nl_one : N0 1 ∧ N1 1 ∧ N2 1 ∧ N3 1 := ⟨(n_all nk_one).1, (n_all nk_one).2.1, (n_all nk_one).2.2 secondWeightStatement_holds, n3_of W.auxiliary_lemma_holds₂ ((n_all nk_one).2.2 secondWeightStatement_holds)⟩
theorem m1_holds : M1 := m1_of openCurveMarkedExtension_holds CurveTowers.T.gm_holds
end ProPGrothendieck.MotivicMarkedExtensions
