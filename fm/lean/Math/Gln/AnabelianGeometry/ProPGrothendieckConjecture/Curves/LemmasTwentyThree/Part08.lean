import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Section02.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Section02.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Section02.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Section02.Lemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Section02.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Section02.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Section02.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part56
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part37
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part44
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part39
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part53
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part42
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part23
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part25
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part54
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part34
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part31
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part21
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part04.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part22
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part25
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part23
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part24
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Conclusion
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part21

namespace ProPGrothendieck.CurveTowers.W
open ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.T.K
theorem j_lt : W.CuspidalLocalTowerLemma := W.lt_of lu_holds₂
theorem cuspidalOrbitLemma_of_metabelian (C) (h : W.CuspidalLeadingTermExists C) : W.CuspidalOrbitLemma C := W.cuspidalOrbitLemma_of_metabelianQuotients C W.surfaceWordWithFirstCusp_holds W.cuspidalLayerLemma_holds h (W.cuspidalConnectingLemma_of lu_holds₂ j_lt (B.inertiaFixedTameClass_of B.c4_of) (W.b1_of lu_holds₂ j_lt (B.layerCount_of' lu_holds₂ B.h0_of B.h1_of) (B.section02_lemma4 lu_holds₂) B.disc_reparametrization_holds B.inertialCentralizerLemma_holds B.c4_of T.L.pt_holds T.L.localDiscEquivariance_holds)
  (W.b3_of lu_holds₂ j_lt T.L.di_holds₂ T.TM_holds₂) T.CD_holds)
theorem cuspidalFrameLemma_holds : W.CuspidalFrameLemma := W.cuspidalFrameLemma_of G.fr_head (A.P.b0_of A.P.discs_statement_holds) classesWithTwoPoles_holds
theorem leadsFormGroups_holds : W.LeadsFormGroups := W.leadsFormGroups_of lu_holds₂ A.P.ordinaryKummerFormExists_holds
theorem normLiftsInCyclicLayer_holds : W.NormLiftsInCyclicLayer := W.normLiftsInCyclicLayer_of lu_holds₂ K.mp_of
theorem meansOfNearSizes_holds : W.MeansOfNearSizes := W.meansOfNearSizes_of_leadsFormGroups lu_holds₂ K.mp_of (K.formDivisionLemma_of_smoothLayers lu_holds₂) leadsFormGroups_holds
theorem rootsOnDisc_holds : W.RootsOnDisc := W.rootsOnDisc_of lu_holds₂ B.h0_of
theorem j_x2 : X.X2 := X.x2_of CurveTowers.S.p1_holds (CurveTowers.S.p2_of CurveTowers.S.p1_holds)
theorem j_x5 : X.X5 := X.x5_of CurveTowers.S.p1_holds (CurveTowers.S.p2_of CurveTowers.S.p1_holds) j_x2 (CurveTowers.S.p3_of CurveTowers.S.p1_holds)
theorem j_a (x3 : X.X3) (p0 : W.P0) (c1 : W.C1) (d0 : W.D0) : W.CuspidalOrbitLemma fun p g => ∃ u, 2 * g = p ^ u + 1 :=
  have ri := W.passageToBoundary_of lu_holds₂ B.h0_of c1
  cuspidalOrbitLemma_of_metabelian _ (W.metabelianQuotients_of_two_mul_eq_pow_add_one cuspidalFrameLemma_holds B.inertialCentralizerLemma_holds W.auxiliary_group_statement_holds W.k1_holds d0 (W.leadingTermsAtGenericPoint_of cuspidalFrameLemma_holds (W.xa_of leadsFormGroups_holds) p0 (X.xi_of CurveTowers.S.p1_holds (CurveTowers.S.p2_of CurveTowers.S.p1_holds) W.x1_holds j_x2 x3 j_x5 (W.x6_of CurveTowers.S.p1_holds (CurveTowers.S.p2_of CurveTowers.S.p1_holds) j_x2 W.x1_holds x3) (W.x8_of CurveTowers.S.s1_holds))
    (W.meansOfUnequalSizes_of_meansOfNearSizes meansOfNearSizes_holds) (W.m2_of classesWithTwoPoles_holds cuspidalFrameLemma_holds normLiftsInCyclicLayer_holds (W.xa_of leadsFormGroups_holds) j_lt T.layerConsequence_c2 T.layerConsequence_d2) classesWithTwoPoles_holds) c1 ri rootsOnDisc_holds (W.cuspidalCircleLeadLemma_of_sized (W.sizedCircleLeadLemma_of_passageToBoundary lu_holds₂ (K.formDivisionLemma_of_smoothLayers lu_holds₂) normLiftsInCyclicLayer_holds ri)))
end ProPGrothendieck.CurveTowers.W
