import Gln.Functoriality.SmallRank.Assembly.MainTheorems.ModusPonens
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.Main
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.Criterion
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.Main
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.EulerFactorInduction
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.SerreConjecture
import Gln.Functoriality.SmallRank.Assembly.Ramanujan.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.Main
import Gln.Functoriality.SmallRank.Assembly.SatoTate.OnePlace
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.JacquetLanglands.Main
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Main02
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.Main
namespace ModularityTheorems
theorem ellipticCurves : TotallyRealModularity.Main := TotallyRealModularity.main
theorem dedekind : DedekindConjecture.Dedekind := DedekindConjecture.dedekind
theorem soluble : SolubleTowers.BaseChange ∧ SolubleTowers.Towers ∧ SolubleTowers.Radical ∧ SolubleTowers.ArtinInside ∧ SolubleTowers.DedekindInside := SolubleTowers.main
theorem serreSoluble : SolubleTowers.SerreSoluble := SolubleTowers.serreSoluble
theorem descent : NonSolubleDescent.NonSolubleDescentTheorem := NonSolubleDescent.main
theorem schur : SchurFunctorLifts.TemperedSatoTateOfGeneric ∧ SchurFunctorLifts.OnePlaceCriterion₂ ∧ SchurFunctorLifts.JointSatoTate := ⟨SchurFunctorLifts.theorem1, SchurFunctorLifts.theorem2, SchurFunctorLifts.theorem3⟩
theorem cmCurves : EllipticTateModule.CMEllipticCurveModularHasseWeil := EllipticTateModule.main.1
theorem fermatCurves : DiagonalCurves.Main := DiagonalCurves.main
theorem jacquetLanglands : QuaternionJacquetLanglands.M.JacquetLanglandsWeightTwo := QuaternionJacquetLanglands.main
theorem hilbertGalois : HilbertGaloisRepresentation.Main := HilbertGaloisRepresentation.main
theorem moretBailly : MoretBaillyTheory.MoretBaillyPop := MoretBaillyTheory.mb
end ModularityTheorems
