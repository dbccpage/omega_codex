import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part01
namespace ClosedImplications
theorem ellipticCurvesOf : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.UnitarySimilitudeShimura.HasCoh → _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace → _root_.TotallyRealModularity.Main := ClosedImplications.FirstModularityImplications.main
theorem ellipticCurvesBOf : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.UnitarySimilitudeShimura.HasCoh → _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace → _root_.TotallyRealEllipticStatement.Main := ClosedImplications.FirstModularityImplications.totallyRealEllipticStatement_of_galoisReps
theorem satoTateCMOf : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.UnitarySimilitudeShimura.HasCoh → _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace → _root_.TotallyRealModularity.SatoTateNonCMTotallyReal := ClosedImplications.FirstModularityImplications.satoTateCM
theorem realJOf : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.UnitarySimilitudeShimura.HasCoh → _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace → _root_.TotallyRealModularity.RealJModularityAwayFrom0And1728 := ClosedImplications.FirstModularityImplications.realJInvariant_of_galoisReps
theorem genus2Of : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.UnitarySimilitudeShimura.HasCoh → _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace → _root_.TotallyRealModularity.ReciprocalGenusTwoModularity := ClosedImplications.FirstModularityImplications.genus2
theorem dedekindOf : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.DedekindConjecture.Dedekind := ClosedImplications.DK.dedekind
theorem solubleOf : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.SolubleTowers.BaseChange ∧ _root_.SolubleTowers.Towers ∧ _root_.SolubleTowers.Radical ∧ _root_.SolubleTowers.ArtinInside ∧ _root_.SolubleTowers.DedekindInside := ClosedImplications.SO.main
theorem serreSolubleOf : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.SolubleTowers.SerreSoluble := ClosedImplications.SO.serreSoluble
theorem descentOf : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.NonSolubleDescent.NonSolubleDescentTheorem := ClosedImplications.AuxiliaryAutomorphy.main
theorem schurOf : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.SchurFunctorLifts.TemperedSatoTateOfGeneric ∧ _root_.SchurFunctorLifts.OnePlaceCriterion₂ ∧ _root_.SchurFunctorLifts.JointSatoTate := fun hG =>
  ⟨ClosedImplications.SL.theorem1 hG, ClosedImplications.SL.theorem2 hG, ClosedImplications.SL.theorem3 hG⟩
theorem fermatCurvesOf : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.DiagonalCurves.Main := ClosedImplications.ClosedMainImplication.main
theorem jacquetLanglandsOf : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.QuaternionJacquetLanglands.M.JacquetLanglandsWeightTwo := ClosedImplications.TotallyRealBaseChange.main
theorem hilbertGaloisOf : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace → _root_.HilbertGaloisRepresentation.Main := fun hG hS =>
  ClosedImplications.AuxiliaryAscent.main_from hG (ClosedImplications.AuxiliaryAscent.A.M.galU hG (ClosedImplications.TotallyRealBaseChange.gj hG) (ClosedImplications.TotallyRealBaseChange.ji hG) hS.1) (ClosedImplications.TotallyRealBaseChange.U.totallyRealBaseChangeCuspidal_of_hypothesis_restated hG) (ClosedImplications.TotallyRealBaseChange.ji hG)
    _root_.QuaternionJacquetLanglands.U.uExt _root_.QuaternionJacquetLanglands.U.uRes _root_.QuaternionJacquetLanglands.U.exQ
theorem ramSq_noSiegel_baseChange_induction_of_hypotheses : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → 
    ((_root_.CyclicBaseChange.RamAlg ∧ _root_.CyclicBaseChange.RamSq ∧ _root_.CyclicBaseChange.Bound ∧ _root_.CyclicBaseChange.Quarter ∧ _root_.CyclicBaseChange.OneFin ∧ _root_.CyclicBaseChange.RamanujanRankLeSix ∧ _root_.CyclicBaseChange.RamanujanEssentiallySelfDualGL7 ∧
      _root_.CyclicBaseChange.BaseChangeCuspidalPrimeRank) ∧ (_root_.CyclicBaseChange.RamanujanTemperedOfSquareIntegrableCoefficient ∧ _root_.CyclicBaseChange.TemperedOfTemperedAtOnePlace ∧ _root_.CyclicBaseChange.HeckeUEigenvalueBound ∧ _root_.CyclicBaseChange.RamAlgSol) ∧
      (_root_.CyclicBaseChange.PrimeIdeal ∧ _root_.CyclicBaseChange.Trichotomy ∧ _root_.CyclicBaseChange.SatoTateGL2 ∧
      _root_.CyclicBaseChange.LevelStep ∧ _root_.CyclicBaseChange.SymmetricCubeLiftGL3 ∧ _root_.CyclicBaseChange.SatoTateDichotomyGL3) ∧ (_root_.CyclicBaseChange.SymExact ∧ _root_.CyclicBaseChange.LiftExact ∧ _root_.CyclicBaseChange.Exclusive) ∧
      _root_.CyclicBaseChange.SymmetricSquareAdjointLiftsGL3 ∧ _root_.CyclicBaseChange.FrobSchur) ∧ (_root_.CyclicBaseChange.AsaiPole ∧ _root_.CyclicBaseChange.ExtSq ∧ _root_.CyclicBaseChange.ExtSqSharp ∧ _root_.CyclicBaseChange.OrthogonalSymplecticDichotomy) ∧ (_root_.CyclicBaseChange.AsaiPoleAll ∧ _root_.CyclicBaseChange.SignPole) ∧
    (_root_.CyclicBaseChange.RamanujanLowRankSolubleSubfield ∧ _root_.CyclicBaseChange.RamTwist ∧
      _root_.CyclicBaseChange.BoundEven ∧ _root_.CyclicBaseChange.BoundInf ∧ _root_.CyclicBaseChange.InfinitePlaceBoundTowardRamanujan) ∧ (_root_.CyclicBaseChange.OneInf ∧ _root_.CyclicBaseChange.OneAny ∧
      _root_.CyclicBaseChange.NoSiegel ∧ _root_.CyclicBaseChange.NoSiegelZeroRankLeSix) ∧
    _root_.CyclicBaseChange.CyclicBaseChangeTotallyComplex ∧ _root_.CyclicBaseChange.QuadraticInductionTotallyComplex := ClosedImplications.AutomorphicImplications.main
theorem ellipticCurves : _root_.TotallyRealModularity.Main := ellipticCurvesOf ModusPonensForm.ga1 _root_.LocalLanglandsCorrespondence.Top.coh _root_.HilbertGaloisRepresentation.g1
theorem ellipticCurvesB : _root_.TotallyRealEllipticStatement.Main := ellipticCurvesBOf ModusPonensForm.ga1 _root_.LocalLanglandsCorrespondence.Top.coh _root_.HilbertGaloisRepresentation.g1
theorem satoTateCM : _root_.TotallyRealModularity.SatoTateNonCMTotallyReal := satoTateCMOf ModusPonensForm.ga1 _root_.LocalLanglandsCorrespondence.Top.coh _root_.HilbertGaloisRepresentation.g1
theorem realJInvariant_modularity : _root_.TotallyRealModularity.RealJModularityAwayFrom0And1728 := realJOf ModusPonensForm.ga1 _root_.LocalLanglandsCorrespondence.Top.coh _root_.HilbertGaloisRepresentation.g1
theorem genus2 : _root_.TotallyRealModularity.ReciprocalGenusTwoModularity := genus2Of ModusPonensForm.ga1 _root_.LocalLanglandsCorrespondence.Top.coh _root_.HilbertGaloisRepresentation.g1
theorem dedekind : _root_.DedekindConjecture.Dedekind := dedekindOf ModusPonensForm.ga1
theorem soluble : _root_.SolubleTowers.BaseChange ∧ _root_.SolubleTowers.Towers ∧ _root_.SolubleTowers.Radical ∧ _root_.SolubleTowers.ArtinInside ∧ _root_.SolubleTowers.DedekindInside := solubleOf ModusPonensForm.ga1
theorem serreSoluble : _root_.SolubleTowers.SerreSoluble := serreSolubleOf ModusPonensForm.ga1
theorem descent : _root_.NonSolubleDescent.NonSolubleDescentTheorem := descentOf ModusPonensForm.ga1
theorem schur : _root_.SchurFunctorLifts.TemperedSatoTateOfGeneric ∧ _root_.SchurFunctorLifts.OnePlaceCriterion₂ ∧ _root_.SchurFunctorLifts.JointSatoTate := schurOf ModusPonensForm.ga1
theorem fermatCurves : _root_.DiagonalCurves.Main := fermatCurvesOf ModusPonensForm.ga1
theorem jacquetLanglands : _root_.QuaternionJacquetLanglands.M.JacquetLanglandsWeightTwo := jacquetLanglandsOf ModusPonensForm.ga1
theorem hilbertGalois : _root_.HilbertGaloisRepresentation.Main := hilbertGaloisOf ModusPonensForm.ga1 _root_.HilbertGaloisRepresentation.g1
theorem ra : 
    ((_root_.CyclicBaseChange.RamAlg ∧ _root_.CyclicBaseChange.RamSq ∧ _root_.CyclicBaseChange.Bound ∧ _root_.CyclicBaseChange.Quarter ∧ _root_.CyclicBaseChange.OneFin ∧ _root_.CyclicBaseChange.RamanujanRankLeSix ∧ _root_.CyclicBaseChange.RamanujanEssentiallySelfDualGL7 ∧
      _root_.CyclicBaseChange.BaseChangeCuspidalPrimeRank) ∧ (_root_.CyclicBaseChange.RamanujanTemperedOfSquareIntegrableCoefficient ∧ _root_.CyclicBaseChange.TemperedOfTemperedAtOnePlace ∧ _root_.CyclicBaseChange.HeckeUEigenvalueBound ∧ _root_.CyclicBaseChange.RamAlgSol) ∧
      (_root_.CyclicBaseChange.PrimeIdeal ∧ _root_.CyclicBaseChange.Trichotomy ∧ _root_.CyclicBaseChange.SatoTateGL2 ∧
      _root_.CyclicBaseChange.LevelStep ∧ _root_.CyclicBaseChange.SymmetricCubeLiftGL3 ∧ _root_.CyclicBaseChange.SatoTateDichotomyGL3) ∧ (_root_.CyclicBaseChange.SymExact ∧ _root_.CyclicBaseChange.LiftExact ∧ _root_.CyclicBaseChange.Exclusive) ∧
      _root_.CyclicBaseChange.SymmetricSquareAdjointLiftsGL3 ∧ _root_.CyclicBaseChange.FrobSchur) ∧ (_root_.CyclicBaseChange.AsaiPole ∧ _root_.CyclicBaseChange.ExtSq ∧ _root_.CyclicBaseChange.ExtSqSharp ∧ _root_.CyclicBaseChange.OrthogonalSymplecticDichotomy) ∧ (_root_.CyclicBaseChange.AsaiPoleAll ∧ _root_.CyclicBaseChange.SignPole) ∧
    (_root_.CyclicBaseChange.RamanujanLowRankSolubleSubfield ∧ _root_.CyclicBaseChange.RamTwist ∧
      _root_.CyclicBaseChange.BoundEven ∧ _root_.CyclicBaseChange.BoundInf ∧ _root_.CyclicBaseChange.InfinitePlaceBoundTowardRamanujan) ∧ (_root_.CyclicBaseChange.OneInf ∧ _root_.CyclicBaseChange.OneAny ∧
      _root_.CyclicBaseChange.NoSiegel ∧ _root_.CyclicBaseChange.NoSiegelZeroRankLeSix) ∧
    _root_.CyclicBaseChange.CyclicBaseChangeTotallyComplex ∧ _root_.CyclicBaseChange.QuadraticInductionTotallyComplex := ramSq_noSiegel_baseChange_induction_of_hypotheses ModusPonensForm.ga1
theorem cmCurves : _root_.EllipticTateModule.CMEllipticCurveModularHasseWeil := _root_.EllipticTateModule.mainCM
end ClosedImplications
