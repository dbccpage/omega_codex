import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part28
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.RadicialLayerNorms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part33
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part38
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part20
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part23
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part36
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part48
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part29
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part32
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part30

namespace ProPGrothendieck.CurveTowers.W
open ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.T.K
theorem j_b (x9 : X.X9) : W.CuspidalOrbitLemma ⊤ :=
  have fn := W.fn_of lu_holds₂
  have ft := W.form_statement_of_smooth_layers lu_holds₂
  have sp := W.cuspidalOneStepLemma_of ft fn W.nr_of
  have ru := W.uniformInertiaBound_of lu_holds₂ j_c1 passageToBoundary_holds
  cuspidalOrbitLemma_of_metabelian _ (W.MB_top_of_hypotheses lu_holds₂ B.inertialCentralizerLemma_holds cuspidalFrameLemma_holds fn W.nodalCurveReduction_holds₃ W.gr_holds leadsFormGroups_holds W.k2_holds j_d0 (W.baseLemma_of sp (W.cl_of cuspidalFrameLemma_holds ft fn sp (W.clusters_of_nodalCurveReduction W.nodalCurveReduction_holds₃) (W.clusters_of_cuspidalFrameLemma cuspidalFrameLemma_holds (A.P.b0_of A.P.discs_statement_holds) A.P.discs_statement_holds)))
    (W.leadsAtGenericPoint_of_nodalCurveReduction cuspidalFrameLemma_holds ft fn W.nr_of W.nodalCurveReduction_holds₃ j_p0 W.gr_holds leadsFormGroups_holds (X.residueFreeLeads_of_lemmas CurveTowers.S.p1_holds (CurveTowers.S.p2_of CurveTowers.S.p1_holds) W.x1_holds j_x2 j_x3 j_x5 (W.x6_of CurveTowers.S.p1_holds (CurveTowers.S.p2_of CurveTowers.S.p1_holds) j_x2 W.x1_holds j_x3) (W.x8_of CurveTowers.S.s1_holds) x9) meansOfNearSizes_holds
      (W.m3_of cuspidalFrameLemma_holds ft fn W.nr_of W.nodalCurveReduction_holds₃ classesWithTwoPoles_holds)) j_c1 passageToBoundary_holds (W.c2_of lu_holds₂ j_c1 passageToBoundary_holds ru) (W.disc_statement_of_uniformInertiaBound lu_holds₂ passageToBoundary_holds ru rootsOnDisc_holds) (W.rootFixedByCentralMaps_of_lu lu_holds₂) (W.sizedCircleLeadLemma_of_passageToBoundary lu_holds₂ (K.formDivisionLemma_of_smoothLayers lu_holds₂) normLiftsInCyclicLayer_holds passageToBoundary_holds))
end ProPGrothendieck.CurveTowers.W
