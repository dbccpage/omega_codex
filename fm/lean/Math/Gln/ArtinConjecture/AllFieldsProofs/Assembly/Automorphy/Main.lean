import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.Main
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.DualTwist.Main
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.KoszulTower
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.ArithmeticHypotheses.FrobeniusCoefficients
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.TensorLattice.Main
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.WildPlaces.Main
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.StageComplexes.Comparison
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Averaging.PrincipalLevel
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.StageComplexes.Main
import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.CharacteristicZeroChains.SmoothReductions
import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.CharacteristicZeroChains.BaseChange
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.WildPlaces.OrdinaryIsogeny
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.AlgebraicModule.CompactInduction
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Chart
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.Ordinary
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.AlgebraicModule.IwahoriAction
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.StageComplexes.DifferentialGradedModule
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.AlgebraicModule.Statements
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.AlgebraicModule.SmoothFreeRepresentation
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Devissage.ParabolicSystem
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Devissage.CoefficientSystem
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.DualTwist.PolynomialDensity
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.InducedTower
import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.CharacteristicZeroChains.Patching
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.DeepPrimes
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.SharpFunctor
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Devissage.Basic
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Assembly.Main
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.Statements
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.DeepPrimesStatements
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.TensorLattice.CompactInductionStatements
import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.CharacteristicZeroChains.Statement
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.StageComplexes.Statements
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Devissage.CohomologyStatement
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Devissage.Statements
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.CohomologyComparison.Statements
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.CohomologyComparison.LevelStatements
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.ArithmeticHypotheses.Statements
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Devissage.ParabolicSystemStatements
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.DualTwist.Statements
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Averaging.Statements
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.SatakeParameters.IsobaricSumStatement
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Assembly.PatchedAbsence
import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.CharacteristicZeroChains.Main
import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.CharacteristicZeroChains.CompactInduction
import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.CharacteristicZeroChains.Annihilation
import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.CharacteristicZeroChains.NullHomotopyBaseChange
import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.CharacteristicZeroChains.ShrinkingLevel
import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.CharacteristicZeroChains.CompactInductionCoefficients
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.StageComplexes.IsomorphismTransfer
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.TensorDecomposition
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Assembly.DevissageToCohomology
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Devissage.Main
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Devissage.ExactSequences
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Devissage.AbsenceExactSequence
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Devissage.FlagTransitivity
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Devissage.BarResolutionKilling
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.CohomologyComparison.ChainCochainPairing
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.CohomologyComparison.Main
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Averaging.KillingCompatibility
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Averaging.Main
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.CohomologyComparison.SphericalActionAtLevel
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.ArithmeticHypotheses.FieldEquality
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.ArithmeticHypotheses.FixedTamePlaces
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.CohomologyComparison.SphericalActionPrincipalLevel
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ThetaMeasures.EfAuto.AutomorphyAssembly

theorem chartZeroIn : ArtinAllFieldsProofs.EfAuto.AlgebraicModule.ChartZeroIn := by
  intro p N _ K R ι _ _ _ _ _ g η I hc h2 hz
  first
  | exact ArtinAllFields.EF.Sh.IsChart.zero hc h2 hz | exact ArtinAllFields.EF.Sh.IsChart.zero h2 hz | exact ArtinAllFields.EF.Sh.IsChart.zero hz
  | exact ArtinAllFields.EF.Sh.IsChart.zero (N := N) hc h2 hz | exact ArtinAllFields.EF.Sh.IsChart.zero (N := N) h2 hz
  | exact ArtinAllFields.EF.Sh.IsChart.zero (N := N) hz | exact hc.zero (N := N) h2 hz | exact hc.zero (N := N) hz

theorem ordIn : ArtinAllFieldsProofs.EfAuto.AlgebraicModule.OrdIn := by
  intro p N _ _ K _ _ V 𝒱 k X
  first
  | exact V.ordinary | exact ArtinAllFields.EF.An.Places.ordinary V 𝒱 k X | exact V.ordinary (𝒱 := 𝒱) (k := k) (X := X)
  | exact ArtinAllFields.EF.An.Places.ordinary (V := V) (𝒱 := 𝒱) (k := k) (X := X)

theorem step1L : ArtinAllFieldsProofs.EfAuto.AlgebraicModule.Step1L :=
  ArtinAllFieldsProofs.EfAuto.fa.Step1J_holds chartZeroIn ordIn ArtinAllFieldsProofs.EfAuto.fa.S1Sharp_holds ArtinAllFieldsProofs.EfAuto.fa.S1Deep_holds (ArtinAllFieldsProofs.EfAuto.AlgebraicModule.algebraicModuleOfActionAndRep_holds ArtinAllFieldsProofs.EfAuto.AlgebraicModule.algebraicModuleRowAction_holds ArtinAllFieldsProofs.EfAuto.AlgebraicModule.algebraicModuleTensorRep_holds) ArtinAllFieldsProofs.EfAuto.fa.S1Tower_holds
    ArtinAllFieldsProofs.EfAuto.fa.S1Whole_holds ArtinAllFieldsProofs.EfAuto.fa.ordinaryAtOffPlaces_holds ArtinAllFieldsProofs.EfAuto.fa.S1OffOrd_holds ArtinAllFieldsProofs.EfAuto.fa.S1OffCone_holds ArtinAllFieldsProofs.EfAuto.fa.S1OffLat_holds

theorem step2L : ArtinAllFieldsProofs.EfAuto.AlgebraicModule.Step2L :=
  ThetaMeasures.EfAuto.CharacteristicZeroChains.step2J_holds ThetaMeasures.EfAuto.CharacteristicZeroChains.s2Valid_holds ThetaMeasures.EfAuto.CharacteristicZeroChains.ChainBaseChange.chainsFreeAndBaseChange_holds ThetaMeasures.EfAuto.CharacteristicZeroChains.s2Kill_holds
    ThetaMeasures.EfAuto.CharacteristicZeroChains.s2NullBC_holds ThetaMeasures.EfAuto.CharacteristicZeroChains.s2Smooth_holds
    (ArtinAllFieldsProofs.EfAuto.StageDecomposition.s2StageJ_holds ThetaMeasures.EfAuto.CharacteristicZeroChains.s2Coef_holds ArtinAllFieldsProofs.EfAuto.StageDecomposition.s2Bridge_holds ArtinAllFieldsProofs.EfAuto.StageDecomposition.dgHomotopyOnComplex_holds ArtinAllFieldsProofs.EfAuto.StageDecomposition.s2IsoNull_holds)
    ThetaMeasures.EfAuto.CharacteristicZeroChains.s2Patch_holds ThetaMeasures.EfAuto.CharacteristicZeroChains.s2Shrink_holds

theorem step12 : ArtinAllFieldsProofs.EfAuto.Step12 :=
  ArtinAllFieldsProofs.EfAuto.fa.Step12J_holds step1L step2L

theorem step34 : ArtinAllFieldsProofs.EfAuto.Step34 :=
  ArtinAllFieldsProofs.EfAuto.br.Step34J_holds
    (ArtinAllFieldsProofs.EfAuto.CohomologyComparison.Step3J_holds ArtinAllFieldsProofs.EfAuto.yBasic_holds ArtinAllFieldsProofs.EfAuto.yExact_holds ArtinAllFieldsProofs.EfAuto.absentSES_holds)
    ArtinAllFieldsProofs.EfAuto.yZeroRes_holds ArtinAllFieldsProofs.EfAuto.barKills_holds ArtinAllFieldsProofs.EfAuto.dualKills_holds
    (ArtinAllFieldsProofs.EfAuto.br.CohBridgeJ_holds ArtinAllFieldsProofs.EfAuto.dualTwist_holds
      (ArtinAllFieldsProofs.EfAuto.AverageP.averageJ_holds ArtinAllFieldsProofs.EfAuto.AverageP.avgKill_holds ArtinAllFieldsProofs.EfAuto.AverageP.averageHeckeCompatibility_holds ArtinAllFieldsProofs.EfAuto.CohomologyComparison.LevelAveraging₂.avgLevel_holds)
      ArtinAllFieldsProofs.EfAuto.CohomologyComparison.sphExistJ_holds)
    ArtinAllFieldsProofs.EfAuto.coefFacts_holds ArtinAllFieldsProofs.EfAuto.fieldEq_holds ArtinAllFieldsProofs.EfAuto.fixedCover_holds ArtinAllFieldsProofs.EfAuto.frobMatch_holds ArtinAllFieldsProofs.EfAuto.sphExist_holds

end ThetaMeasures.EfAuto.AutomorphyAssembly
