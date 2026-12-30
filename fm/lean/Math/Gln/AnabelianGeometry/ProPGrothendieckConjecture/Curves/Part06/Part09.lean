import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part06.Conclusion
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section21.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.HomTheorem.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part07.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section21.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section21.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section21.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section21.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section21.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section21.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section21.Part04

namespace ProPGrothendieck.CurveTowers.T
open ProPGrothendieck.CurveTowers.A
theorem part06_lemma27 : T.GenusOneTuplesLemma :=
  have a0 : ProPGrothendieck.CurveTowers.T.U.SurfaceWordLemma := ProPGrothendieck.CurveTowers.T.U.surfaceWordLemma_of 
  have a1 : ProPGrothendieck.HyperbolicCurves.NonabelianMapGeometricIff := ProPGrothendieck.HyperbolicCurves.th_head.1
  have a2 : ProPGrothendieck.CurveTowers.A.FieldMapsAct := ProPGrothendieck.CurveTowers.A.fieldMapsAct_holds
  have a3 : ProPGrothendieck.CurveTowers.T.U.FixesAtMostOnePlace := ProPGrothendieck.CurveTowers.T.U.fixesAtMostOnePlace_holds 
  have a4 : ProPGrothendieck.CurveTowers.A.GroupTupleLemma := ProPGrothendieck.CurveTowers.A.groupTupleLemma_holds
  have a5 : ProPGrothendieck.CurveTowers.T.U.FX := ProPGrothendieck.CurveTowers.T.U.foxVectorStatement_holds 
  have a6 : ProPGrothendieck.CurveTowers.T.U.LevelMapMemInertiaGroup := ProPGrothendieck.CurveTowers.T.U.levelMapMemInertiaGroup_of a3 a4 a0 a5
  have a7 : ProPGrothendieck.CurveTowers.T.U.T5 := ProPGrothendieck.CurveTowers.T.U.t5_of a1 a2 a0 a6
  have a8 : ProPGrothendieck.CurveTowers.T.U.DeepUnramifiedLayerBases := ProPGrothendieck.CurveTowers.T.U.deepUnramifiedLayerBases_of a4
  have a9 : ProPGrothendieck.CurveTowers.T.U.BoundedLengthWords := ProPGrothendieck.CurveTowers.T.U.boundedLengthWords_holds 
  have a10 : ProPGrothendieck.CurveTowers.T.U.GenusOneSurfaceGroupLemma := ProPGrothendieck.CurveTowers.T.U.genusOneSurfaceGroupLemma_of a8 a9
  have a11 : ProPGrothendieck.CurveTowers.T.GenusOneTuplesLemma := ProPGrothendieck.CurveTowers.T.U.genusOneTuplesLemma_of a0 a7 a10
  a11
theorem part06_lemma2 (ob : T.GenusOneOrbitLemma) : T.GenusOneTheorem :=
  have sm := A.ballToAllCharacters_of_groupTupleLemma A.groupTupleLemma_holds
  gt_of (A.oneLevelConclusion_of_lemma (A.lf_of (A.in_of A.groupTupleLemma_holds sm A.cuspFillingLemma_holds A.homologyModPRigidity_holds A.layerGivesCurveMap_holds (A.h1_of A.groupTupleLemma_holds sm A.l0_holds A.cuspFillingLemma_holds)) A.groupTupleAuxiliaryLemma_holds (A.groupTupleSecondLemma_of_lemma A.g2_holds) A.layerAuxStatement_holds)) A.d3_of part06_lemma27 ob (A.ci_of CurveTowers.L.lc_holds) A.proTwoSectionsEllipticCurve_holds₂
end ProPGrothendieck.CurveTowers.T
