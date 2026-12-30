import Gln.Functoriality.SmallRank.AutomorphicForms.JacquetLanglands.TraceIdentity
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SingleMember
import Gln.Functoriality.SmallRank.Assembly.RamanujanSelbergGL2.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.ShimuraCurve.Main
import Gln.Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.PELDatum
import Gln.Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.OrdinaryFixedPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.ConstantTerm
import Gln.Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.TwistedForm
import Gln.Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.ActionOnTriples
import Gln.Functoriality.SmallRank.TraceFormula.QuaternionComparison.TorusElement
import Gln.Functoriality.SmallRank.TraceFormula.QuaternionComparison.LocalSplittings
import Gln.Functoriality.SmallRank.TraceFormula.QuaternionComparison.LocalQuadraticNorms
import Gln.Functoriality.SmallRank.TraceFormula.QuaternionComparison.QuadraticEmbeddings
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.StrongApproximation
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.UnramifiedPrincipalSeries
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
section
namespace QuaternionJacquetLanglands
theorem gj : QuaternionToGL2Transfer := Z.gjG GT.main
theorem ji : GL2ToQuaternionTransfer := Z.jiG GT.main
theorem m1 : M1 := Z.m1G GT.main
theorem jlT : GlobalJacquetLanglands ∧ JacquetLanglandsIso ∧ QuaternionMultiplicityOne := Z.jacquetLanglands_and_multiplicityOne_of_main GT.main
theorem main : M.JacquetLanglandsWeightTwo := Z.jlG GT.main
theorem jacquetLanglands_statement_holds : IndependentRestatement.Statement := Z.jacquetLanglands_statement_of_main GT.main
theorem bdAll : QuaternionBaseChange ∧ JacquetLanglandsUniqueTwist := ⟨U.bd gj ji, U.jacquetLanglandsUniqueTwist_of_multiplicityOne gj ji m1⟩
end QuaternionJacquetLanglands
end
section
namespace HilbertGaloisRepresentation.D
theorem soft : TwistedShimuraCohomology.StSoft := fun k E₀ _ _ B _ _ _ _ _ N _ C S h => ⟨TwistedShimuraCohomology.TwistedSimilitudeGroup.tg, TwistedShimuraCohomology.TwistedSimilitudeGroup.t2,
  fun w ψ hw => TwistedShimuraCohomology.TwistedSimilitudeGroup.splitW w ψ hw, fun w a hs ha => TwistedShimuraCohomology.TwistedSimilitudeGroup.exists_unique_isTwistedOppositeCentral h.base w a hs ha,
  fun K hKo hKc K' hKo' hKc' => TwistedShimuraCohomology.TwistedSimilitudeGroup.good h K K' hKo hKc hKo' hKc'⟩
theorem geo (h : _root_.UnitarySimilitudeShimura.HasCoh) (sv : TwistedShimuraCohomology.ShVar) : Geo :=
  ⟨h, sv, TwistedShimuraCohomology.stA, soft, TwistedShimuraCohomology.fixedPointsViaConstantTerm_of soft, TwistedShimuraCohomology.LocalRootEigenvalues.eig, TwistedShimuraCohomology.LocalRootEigenvalues.root, TwistedShimuraCohomology.LocalRootEigenvalues.loc soft⟩
theorem g1 (h : _root_.UnitarySimilitudeShimura.HasCoh) (sv : TwistedShimuraCohomology.ShVar) : A.GaloisRepSupercuspidalPlace ∧ A.GaloisRepSteinbergPlace :=
  g1_of (geo h sv) (A.adelicUnitaryGroupFacts_of_strongApproximation QuaternionJacquetLanglands.U.hil QuaternionJacquetLanglands.U.uSoft QuaternionJacquetLanglands.U.uRes QuaternionJacquetLanglands.U.uSpan QuaternionJacquetLanglands.U.sa) BaseChangeAndInduction.Main.localJacquetLanglandsTransfer_holds
    (mIff QuaternionJacquetLanglands.U.alg nrm2 matchedCentralizerProperties_holds) (quaternionAlgebraExists_of_parameters_of_embedding exists_quaternion_parameters arEmb)
end HilbertGaloisRepresentation.D
end
section
namespace HilbertGaloisRepresentation
theorem galU_of_shimuraVariety (sv : TwistedShimuraCohomology.ShVar) : A.UnitaryGaloisCompatibilityAwayFromL := A.M.galU QuaternionJacquetLanglands.gj QuaternionJacquetLanglands.ji (D.g1 LocalLanglandsCorrespondence.Top.coh sv).1
theorem crisU_of_shimuraVariety (sv : TwistedShimuraCohomology.ShVar) : A.UnitaryGaloisRepCrystalline := A.M.crisU (D.g1 LocalLanglandsCorrespondence.Top.coh sv).2
theorem main_of_shimuraVariety (sv : TwistedShimuraCohomology.ShVar) : Main := main_from (galU_of_shimuraVariety sv) QuaternionJacquetLanglands.U.totallyRealBaseChangeCuspidal_holds QuaternionJacquetLanglands.ji QuaternionJacquetLanglands.U.uExt QuaternionJacquetLanglands.U.uRes QuaternionJacquetLanglands.U.exQ
end HilbertGaloisRepresentation
end
