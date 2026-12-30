import Gln.Functoriality.SmallRank.TraceFormula.QuaternionComparison.WeightedOrbitSums
import Gln.Functoriality.SmallRank.TraceFormula.QuaternionComparison.AbstractComparison
import Gln.Functoriality.SmallRank.TraceFormula.LocalMatchingGL2.HyperbolicVanishing
import Gln.Functoriality.SmallRank.TraceFormula.LocalMatchingGL2.SupercuspidalPairs
import Gln.Functoriality.SmallRank.TraceFormula.LocalMatchingGL2.VertexDistance
import Gln.Functoriality.SmallRank.TraceFormula.QuaternionComparison.RationalSimilitudes
import Gln.Functoriality.SmallRank.TraceFormula.QuaternionComparison.SimilitudeGroups
import Gln.Functoriality.SmallRank.TraceFormula.QuaternionComparison.MainInvolution
import Gln.Functoriality.SmallRank.TraceFormula.QuaternionComparison.AdelicConjugacy
import Gln.Functoriality.SmallRank.TraceFormula.QuaternionComparison.TorusElement
import Gln.Functoriality.SmallRank.GaloisRepresentations.ShimuraCurve.TraceIdentity
import Gln.Functoriality.SmallRank.GaloisRepresentations.ShimuraCurve.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.ShimuraCurve.ChangeOfLevel
import Gln.Functoriality.SmallRank.GaloisRepresentations.ShimuraCurve.StableSubspaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.ShimuraCurve.TwoDimensionalSummand
import Gln.Functoriality.SmallRank.GaloisRepresentations.ShimuraCurve.JointEigenvectors
import Gln.Functoriality.SmallRank.GaloisRepresentations.ShimuraCurve.HeckeCharacterTwist
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineSemisimplification.Main
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Functoriality.SmallRank.GaloisRepresentations.ShimuraCurve.SimilitudeComponents
import Gln.Functoriality.SmallRank.GaloisRepresentations.ShimuraCurve.ExtensionByZero
import Gln.Functoriality.SmallRank.GaloisRepresentations.ShimuraCurve.LocalFactorTrace
namespace HilbertGaloisRepresentation.D
structure Geo : Prop where
  coh : _root_.UnitarySimilitudeShimura.HasCoh
  sh : TwistedShimuraCohomology.ShVar
  stA : TwistedShimuraCohomology.StA
  soft : TwistedShimuraCohomology.StSoft
  b1 : TwistedShimuraCohomology.FixedPointsViaConstantTerm
  eig : TwistedShimuraCohomology.LocalRootEigenvalues.Eig
  root : TwistedShimuraCohomology.LocalRootEigenvalues.Root
  loc : TwistedShimuraCohomology.LocalRootEigenvalues.Loc
theorem hyp : OrbitalVanishingOfConstantTerm := orbitalVanishingOfConstantTerm_of owF
theorem matchedCentralizerProperties_holds : MatchedCentralizerProperties := mTor QuaternionJacquetLanglands.U.alg
theorem traceIdentity_of_geometry (g : Geo) (mi : MatchedConjugateIffConjugate) : TIb :=
  traceIdentity_of_matching (b2r g.eig g.root g.loc) rl (cmp owF trW) (mEx QuaternionJacquetLanglands.U.alg QuaternionJacquetLanglands.U.emb adc ideleNormDecomposition_holds) (mBack QuaternionJacquetLanglands.U.alg adc ideleNormDecomposition_holds) mi matchedCentralizerProperties_holds centralExistence_holds
    levelChange_trace_holds gdT g.loc
theorem core' (g : Geo) (mi : MatchedConjugateIffConjugate) : SmallLevelRepresentation :=
  core (ti (traceIdentity_of_geometry g mi) cnB gdT lv g.b1 g.soft g.loc) gdT x1 x2 (x3 _root_.UnitarySimilitudeShimura.crystallineSemisimplificationTwist_holds) x5 _root_.UnitarySimilitudeShimura.stC _root_.UnitarySimilitudeShimura.crystallineSemisimplificationTwist_holds g.b1
    g.soft
theorem g1w' (g : Geo) (mi : MatchedConjugateIffConjugate) : G1w :=
  g1w g.coh g.sh g.stA uni gdT (core' g mi) (tw _root_.UnitarySimilitudeShimura.crystallineSemisimplificationTwist_holds x5)
theorem g1_of (g : Geo) (kit : A.AllAdelicUnitaryGroupFacts) (jl : SimpleTraceFormula.LocalJacquetLanglandsTransfer) (mi : MatchedConjugateIffConjugate) (al : QuaternionAlgebraExists) :
    A.GaloisRepSupercuspidalPlace ∧ A.GaloisRepSteinbergPlace :=
  ⟨galoisRepSupercuspidalPlace_of_nonvanishing kit (similitudeGroupFactsForAll_of_hypotheses QuaternionJacquetLanglands.U.alg QuaternionJacquetLanglands.U.emb kit) al trEx (pairSc hyp jl) xe (nonvanishingSupercuspidal_of_hypotheses gdT x2) (g1w' g mi) _root_.UnitarySimilitudeShimura.E.eIso
      _root_.UnitarySimilitudeShimura.crystallineSemisimplificationTwist_holds _root_.UnitarySimilitudeShimura.E.eSplit,
    galoisRepSteinbergPlace_of_nonvanishing kit (similitudeGroupFactsForAll_of_hypotheses QuaternionJacquetLanglands.U.alg QuaternionJacquetLanglands.U.emb kit) al trEx (pairSt owF hyp) xe (nonvanishingSteinberg_of_hypothesis gdT) (g1w' g mi) _root_.UnitarySimilitudeShimura.E.eIso
      _root_.UnitarySimilitudeShimura.crystallineSemisimplificationTwist_holds _root_.UnitarySimilitudeShimura.E.eSplit⟩
end HilbertGaloisRepresentation.D
