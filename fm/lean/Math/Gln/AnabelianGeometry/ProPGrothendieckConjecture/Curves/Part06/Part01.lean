import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part06.Conclusion
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Section02.Assembly
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Section02.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Section02.Part04

namespace ProPGrothendieck.CurveTowers.W
open ProPGrothendieck.CurveTowers.A
theorem j_top : (W.CuspidalOrbitLemma (fun p g => ∃ u, 2 * g = p ^ u + 1) → W.C0) ∧ (W.CuspidalOrbitLemma ⊤ → W.CanonicalCuspTheorem) :=
  have sm := A.ballToAllCharacters_of_groupTupleLemma A.groupTupleLemma_holds
  W.join_of (A.oneLevelConclusion_of_lemma (A.lf_of (A.in_of A.groupTupleLemma_holds sm A.cuspFillingLemma_holds A.homologyModPRigidity_holds A.layerGivesCurveMap_holds (A.h1_of A.groupTupleLemma_holds sm A.l0_holds A.cuspFillingLemma_holds)) A.groupTupleAuxiliaryLemma_holds (A.groupTupleSecondLemma_of_lemma A.g2_holds) A.layerAuxStatement_holds)) (W.q1_of A.fieldMapsAct_holds)
    (A.q2_of HyperbolicCurves.th_head.1 A.cuspFillingLemma_holds A.homologyModPRigidity_holds A.fieldMapsAct_holds A.w0_of) A.d3_of (A.ci_of CurveTowers.L.lc_holds) A.proTwoSectionsEllipticCurve_holds₂
theorem c0_head : W.C0 ∧ W.MembersOfGenusPredPrime := ⟨j_top.1 OB_two_mul_eq_pow_add_one, W.cm_of⟩
end ProPGrothendieck.CurveTowers.W
