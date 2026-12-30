import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.SerreFlat
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.ConjugateSelfDualForm
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.ExactBaseChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.TwistingCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.SelfDualTwist
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.CommonInductionMember
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.CyclicDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Main
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Main02
namespace TotallyRealModularity.G
theorem infinitesimalCharWeakBaseChange_holds : InfinitesimalCharWeakBaseChange := infinitesimalCharWeakBaseChange_of_weakInduction CyclicBaseChange.T.op.aiW CyclicBaseChange.T.reRes (ArchimedeanWhittakerTheory.weakTensorInfinitesimalCharacter_holds CyclicBaseChange.T.op.core.gl)
theorem commonInductionMember_holds : CommonInductionMember := comOf CyclicBaseChange.T.op.aiW CyclicBaseChange.T.op.bcW adj (CyclicBaseChange.bcF CyclicBaseChange.T.op.core.gl) trEq' baseChangeInductionTraces_holds
theorem residualPotentialAutomorphy_primeField (k : LgK) (s : IntersectionSolubleTotallyReal) : ResidualPotentialAutomorphy 6 entriesInPrimeField :=
  residual_potential_automorphy_primeField_implication BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ BaseChangeAndInduction.Main.glob MoretBaillyTheory.twistedModularCurvePoint_holds modFld k s cmCurveTorsionFieldSoluble_holds chebotarevDegreeOne_holds bcX (cuspCMOf chebotarevDegreeOne_holds)
variable (s : UnitaryTraceFormula.TwistedSpectralExpansion)
include s
theorem galoisRepParallelEvenWeight_holds : GaloisRepParallelEvenWeight := galUOf HilbertGaloisRepresentation.patchG (HilbertGaloisRepresentation.splitCMFieldFamilyExists_holds QuaternionJacquetLanglands.U.exQ)
  (locUOf (AutomorphyLifting.E.galoisRepresentationExistsEveryRank_holds (AutomorphyLifting.E.inp s)) existsConjugateTwistingCharacter_holds infinitesimalCharWeakBaseChange_holds (bcU LocalLanglandsCorrespondence.Top.theoremC) twoCharactersParallelWeight_holds BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂)
theorem egU : DisjointCMDescent := disjointCMDescentImplication_holds ⟨CyclicBaseChange.T.op.core.gl, CyclicBaseChange.T.op.op4.op3.supercuspidalCorrespondenceExists_holds⟩ (galoisRepParallelEvenWeight_holds s) commonInductionMember_holds cuspidalityParallelWeight_holds infinitesimalCharWeakBaseChange_holds CyclicBaseChange.T.op.bcW
  CyclicBaseChange.T.op.op4.op3.op2.tensorSymmetricClause_cmField (CyclicBaseChange.bcF CyclicBaseChange.T.op.core.gl) baseChangeInductionTraces_holds cc
theorem solubleDescentParallelWeight_holds : SolubleDescentParallelWeight := solUOf (galoisRepParallelEvenWeight_holds s) infinitesimalCharWeakBaseChange_holds SolubleTowers.M.ac LocalLanglandsCorrespondence.Top.theoremC (CyclicBaseChange.bcF CyclicBaseChange.T.op.core.gl) trEq' baseChangeInductionTraces_holds
theorem fontaineMazurOddWeight_of_residual (k : LgK) (C : ℕ) (Q : ResidualMatrixCondition) (h : 6 ≤ C) (r : ResidualPotentialAutomorphy C Q) : FontaineMazurOddWeight C Q :=
  fontaineMazur_oddWeight_implication (AutomorphyLifting.E.automorphy_lifting_step_cm s) k (egU s) (solubleDescentParallelWeight_holds s) C Q h r
end TotallyRealModularity.G
