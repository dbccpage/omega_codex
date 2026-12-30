import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Descent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CharacterDisc.MatchedRows
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Forms.TwistedCanonical
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Forms.HyperellipticFibres
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.HomTheorem.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.AbelianQuotient.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowers.SurjectiveRationalPart
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowers.WeightsPermuted

namespace ProPGrothendieck.CurveTowers
theorem and_retractionRigidBallConclusion_holds : CurveOfCurveAtOnePlace ∧ RetractionRigidBallConclusion := by
  refine ⟨?_, em_holds⟩
  have ui := UI_of_UG2 HyperbolicCurves.isomorphismGeometricOverBase_and_examples.2.2
  have e1 := e1_of (l1_of (l0_of IR.normalSubgroupsSpanEqually_holds IR.b1_holds IR.t3_holds (smoothCharacterLemma_of_smoothVectorsLemma dn_holds (smoothVectorsLemma_of IR.projectivePGroupCommutingPowers_holds)))) (l2_of r1_holds r2_holds) (layerAuxiliaryLemma_of_layerIndependenceLemma ui (group_statement_of_layer_independence HyperbolicCurves.nonhyperellipticGenusSixCondition_holds HyperbolicCurves.t9_holds HyperbolicCurves.twistedCanonical_holds IR.normalSubgroupsSpanEqually_holds ui) group_auxiliary_statement_holds) deeperRetractionLayers_holds
  intro p _ g K κ Ω Q E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M ι h j π a b h1 h2 h3 h4 h5 h6 h7 h8 h9 t r m
  exact e3_holds p g K κ Ω Q E M ι h j π a b h1 h2 h3 h4 h5 h6 h7 h8 h9 (e2_of HyperbolicCurves.th_head.1 p g K κ Ω Q E M ι h j π a b h1 h2 h3 h4 h5 h6 h7 h8 h9 (e1 p g K κ Ω Q E M ι h j π a b h1 h2 h3 h4 h5 h6 h7 h8 h9 t r m))
end ProPGrothendieck.CurveTowers
