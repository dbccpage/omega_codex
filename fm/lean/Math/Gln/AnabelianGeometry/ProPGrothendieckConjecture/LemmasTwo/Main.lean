import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part35
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part32
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part33
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part38
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part37
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part29
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part21
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part36
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part30
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part31
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part34
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part39
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part20
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part23
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.FiniteOrderExponent

namespace ProPGrothendieck.MotivicMarkedExtensions
theorem property_at_zero (z0 : ∀ (p : ℕ) [Fact p.Prime], AbsoluteGenusZero.Z0 p) (rc : IR.SingleIrreducibleLayer.WeightedBaseCurveCase) : MotivesAndWeightsGiveCurveOfGenus 0 :=
  have rg := retractionAndMarks_of_stepOffLeaf tw_holds
  have rt := retractionClaim_of_marks rg rk_holds
  genusClaim_zero_of_lemmas lm_holds local_curve_over_fixed_field_holds (lf_of nodalCurveReduction_holds₅) l3_holds co_holds (nf_of sh_holds rg auxMarkingOrReciprocity_holds rt (cuspLikeOnePlaceToAll_of rg auxMarkingOrReciprocity_holds rt sq_holds lq_holds lm_holds (localDataTransfer_of sh_holds) local_curve_over_fixed_field_holds curveAtEachPlace_holds rk_holds)
    (leafPreserved_of_stepOffLeaf tw_holds tr_holds) nodeOnCompletedLayer_holds (pl_of sh_holds (noWeightTwoQuotient_of rc))) z0
theorem n_all {h : ℕ} (k : MotivesAndWeightsGiveCurveOfGenus h) : N0 h ∧ N1 h ∧ (SecondWeightStatement → N2 h) := n_of k surfaceGroupThreePointCase_holds (no_of CuspidalExtension.finiteOrderExponent_CZ_holds) openWeights_holds
end ProPGrothendieck.MotivicMarkedExtensions
