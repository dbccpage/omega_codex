import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.ParallelWeight
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.SubgroupsNormalizedBySL2
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.TwistFrobeniusPolynomials
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Dickson
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.CrystallineInertia
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.DihedralCase
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.CrystallineLogarithm
import Gln.Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.FromTwistedTraceFormula
import Gln.Functoriality.SmallRank.TraceFormula.TwistedAssembly.Main
section
namespace TotallyRealModularity.G
theorem residual_potential_automorphy_primeField : ResidualPotentialAutomorphy 6 entriesInPrimeField := residualPotentialAutomorphy_primeField lgK intersectionSolubleTotallyReal_holds
theorem bigImageParallelWeight_holds : BigImageParallelWeight := bigUOf dicksonTrichotomy_holds inU
variable (s : UnitaryTraceFormula.TwistedSpectralExpansion)
include s
theorem fontaineMazurOddWeight_of_residualPotentialAutomorphy (C : ℕ) (Q : ResidualMatrixCondition) (h : 6 ≤ C) (r : ResidualPotentialAutomorphy C Q) : FontaineMazurOddWeight C Q := fontaineMazurOddWeight_of_residual s lgK C Q h r
theorem fmS : FontaineMazurStatements.FontaineMazurParallelWeight := fontaineMazur_of_oddWeight (fontaineMazurOddWeight_of_residualPotentialAutomorphy s 6 entriesInPrimeField le_rfl residual_potential_automorphy_primeField) lgK RamanujanSelberg.up
theorem automorphyBigResidualImage_aux : RankTwoAutomorphy.AutomorphyBigResidualImage := automorphyBigResidualImage_of_fontaineMazur (fmS s)
theorem compatibleSystems_holds : FontaineMazurStatements.CompatibleSystemModularityParallel := sysOf (fmS s) bigImageParallelWeight_holds
end TotallyRealModularity.G
end
section
namespace TotallyRealModularity.G
theorem spec : UnitaryTraceFormula.TwistedSpectralExpansion := UnitaryTraceFormula.spec_of TwistedTraceFormula.spec
theorem fm : FontaineMazurStatements.FontaineMazurParallelWeight := fmS spec
theorem automorphyBigResidualImage_holds : RankTwoAutomorphy.AutomorphyBigResidualImage := automorphyBigResidualImage_aux spec
theorem sys : FontaineMazurStatements.CompatibleSystemModularityParallel := compatibleSystems_holds spec
theorem automorphyRankTwoSystem_holds : RankTwoAutomorphy.AutomorphyRankTwoSystem := automorphy_statement_transfer sys
theorem galUMain : GaloisRepParallelEvenWeight := galoisRepParallelEvenWeight_holds spec
end TotallyRealModularity.G
end
