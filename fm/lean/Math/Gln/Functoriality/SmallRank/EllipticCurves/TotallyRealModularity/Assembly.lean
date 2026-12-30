import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.Main
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Main
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.Criterion
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.TwistAndSplitting
import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.QuadraticTwist
import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.AutomorphicInduction
import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.Modularity
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GenusTwoCharacterSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.DecompositionClauses
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SingleMember
import Gln.Functoriality.SmallRank.AutomorphicForms.JacquetLanglands.Main
section
namespace TotallyRealModularity
theorem setup : Setup := EllipticTateModule.setup_coh LocalLanglandsCorrespondence.Top.coh
theorem exS' : ExS := exS CyclicBaseChange.T.op.core.gl CyclicBaseChange.T.op.op4.op3.supercuspidalCorrespondenceExists_holds CyclicBaseChange.T.op.op4.op3.recT CyclicBaseChange.T.op.op4.op3.X2'
variable (L : Lift2)
include L
theorem main_of : Main := final ⟨setup, L⟩
theorem totallyRealElliptic_main_of_inputs : TotallyRealEllipticStatement.Main := finalB ⟨setup, L⟩
theorem satoTateCM_lift : SatoTateNonCMTotallyReal :=
  satoTateCM_of (modT setup L) (stOf CyclicBaseChange.satoTate2 CyclicBaseChange.primeIdealThm RamanujanSelberg.up dn gm weightTwoIffInfinitesimalCharacter_holds quad)
theorem realJModularityAwayFrom0And1728_of_inputs : RealJModularityAwayFrom0And1728 := realJOf RamanujanSelberg.tr RamanujanSelberg.mod RamanujanSelberg.up gm goodModelTransport_holds
  (realJInvariantModularityOfInputs_holds gm (modF setup L) bcX trEq' baseChangeInductionTraces_holds CyclicBaseChange.T.op.bcW tw1 gSpl tw2 totallyRealApproximation_holds qCh exS')
theorem genus2_of : ReciprocalGenusTwoModularity :=
  genus2Of RamanujanSelberg.main (formOfOf RamanujanSelberg.up weightTwoIffInfinitesimalCharacter_holds (modT setup L)) (residueExtensionPointCountsOfInputs_holds gm EllipticTateModule.L.pm EllipticTateModule.L.n2) cubicCharacterSumIdentities_holds nrm
end TotallyRealModularity
end
section
namespace TotallyRealModularity
theorem lift2_of_supercuspidal_of_steinberg (h : HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace) (h' : HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) : Lift2 :=
  RankTwoModularityLifting.lift2 ⟨QuaternionJacquetLanglands.gj, QuaternionJacquetLanglands.ji, HilbertGaloisRepresentation.A.M.auxiliaryStatements_hold, HilbertGaloisRepresentation.A.M.notDet, HilbertGaloisRepresentation.A.M.galU QuaternionJacquetLanglands.gj QuaternionJacquetLanglands.ji h, HilbertGaloisRepresentation.A.M.crisU h'⟩
theorem main_of_count (h : HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace) (h' : HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) : Main := main_of (lift2_of_supercuspidal_of_steinberg h h')
end TotallyRealModularity
end
