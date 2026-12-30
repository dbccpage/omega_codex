import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CoverFamilies.UnitValues
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CoverFamilies.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.NumberFields.Window.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Lattices.LengthsOfValues.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.ComplexPlace.ComplexModules
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part03
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part06
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part08
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.ChangeOfCentreEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.SmallPowersEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.SidesLiftsCentralMaps
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.CharacterApproximation.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.NodesLiftCharts
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.SmallJets.Statement
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part11
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.ExtensionAndOrthogonality
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.Nodes.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.MoveLaws
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.SmallJets.Reduction
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.SmallJets.Sides
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Lift.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.DegreeOnePoint.AllDegrees
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.SmallJets.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.MainEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.ImageEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CarriersInCharts.Main
import Gln.AbelianVarieties.MumfordTate.TateForms.Parts.Part04
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.Main

namespace TranscendenceDegreeOne.Two
open TranscendenceDegreeOne.E
theorem ground : UnitValuesStatement ∧ FamilyBlocksStatement ∧ SinglePlaceStatement ∧ FixedPlaceWindowProperty ∧ FreePointLengthStatement ∧ GeneralPointLengthStatement := ⟨unitValuesStatement_holds, family_blocks_holds, one_complex_place, window_proposition, freePointLengthStatement_holds, lengths_of_values_general_point⟩
theorem cones.{u} : (MeanIndependentOfCopySet.{u} ∧ OffStatement.{u} ∧ CommutatorBesideFreeSource.{u} ∧ ConstantsTimesColumns.{u} ∧ ShiftedPointFar.{u} ∧ DistanceToMeanNonexpanding.{u} ∧ ColumnShiftStatement.{u} ∧ MeanOfShiftsStatement.{u} ∧ GradedPointExchangeMap.{u} ∧
    MeanStatement.{u} ∧ ConeEndCount.{u}) ∧ PeriodBoundChainProperty ∧ MumfordTateTateForms.LU.BasStmt ∧ BlocksOfFixedPointsAndMeans := ⟨cone_end, chainStmt, MumfordTateTateForms.LU.basStmt, blocks_of_fixed_points_and_means⟩
theorem regs : PartsDef34 := regsStmt
theorem hull : HullPointLaws := hullPointLaws_holds
theorem jets : JetProperty := jetProperty_holds
theorem sideOperationFacts_statement : BasicLawsStatement := basicLawsStatement_holds
theorem more : Ca.CarrierOrthogonalityProperty := Ca.sides_lifts_central_maps sideOperationFacts_statement jets
theorem und : MovesAndCarriersStatement := character_approximation_of_jet jets sideOperationFacts_statement
theorem ort : Ca.CarrierOrthogonality := Ca.carrierOrthogonality_of_jets_and_lifts jets sideOperationFacts_statement more
theorem car : CarrierStatement := Ca.carrierProperty_holds sideOperationFacts_statement und regs more ort
theorem nod : NodesStatement := nodes_of_register_and_names registerStatement_holds names_shifts_exchanges
theorem lift : NodeLiftStatement := lift_statement_holds
theorem deep : DeepLevelStatement := deepStmt sideOperationFacts_statement regs lift
theorem whittakerProperty : WholeJetsIsometricOnLow := whole_jets_isometric_on_low
theorem bar : ValueAlongCurveStatement := bar_all whittakerProperty whole_jets_laws whole_jets_are_images
theorem cp : JetTransferStatement := local_values_small_powers
theorem cut : MumfordTateTateForms.LU.S.TruncationSmallJet ∧ MumfordTateTateForms.LU.S.TruncatedSeriesPolynomial ∧ MumfordTateTateForms.LU.S.TruncationLowPolynomialProperty :=
  cut_and_truncatedSeriesPolynomial_and_low
theorem ats : AtomsStatement ∧ OrdStmt := ⟨SA.auxiliary_statement_holds₇, SA.order_statement_holds⟩
theorem smallJetsStatement_holds : SmallJetsStatement := SB.smallJets_of_wholeJetsIsometricOnLow whittakerProperty
theorem some : TameFramesAlongScalesExist ∧ ScaleDataExist ∧ PtStmt ∧ LocalDataExist₂ := ⟨parts_lemma71, parts_lemma85, point_proposition window_proposition, local_change_of_centre⟩
theorem all.{u} : (UnitValuesStatement ∧ FamilyBlocksStatement ∧ SinglePlaceStatement ∧ FixedPlaceWindowProperty ∧ FreePointLengthStatement ∧ GeneralPointLengthStatement) ∧
    ((MeanIndependentOfCopySet.{u} ∧ OffStatement.{u} ∧ CommutatorBesideFreeSource.{u} ∧ ConstantsTimesColumns.{u} ∧ ShiftedPointFar.{u} ∧ DistanceToMeanNonexpanding.{u} ∧ ColumnShiftStatement.{u} ∧ MeanOfShiftsStatement.{u} ∧ GradedPointExchangeMap.{u} ∧
      MeanStatement.{u} ∧ ConeEndCount.{u}) ∧ PeriodBoundChainProperty ∧ MumfordTateTateForms.LU.BasStmt ∧ BlocksOfFixedPointsAndMeans) ∧ (PartsDef34 ∧ HullPointLaws) ∧
    (BasicLawsStatement ∧ Ca.CarrierOrthogonalityProperty ∧ MovesAndCarriersStatement ∧ Ca.CarrierOrthogonality ∧ CarrierStatement) ∧ (NodesStatement ∧ NodeLiftStatement ∧ DeepLevelStatement) ∧
    (WholeJetsIsometricOnLow ∧ ValueAlongCurveStatement ∧ JetTransferStatement ∧ (MumfordTateTateForms.LU.S.TruncationSmallJet ∧ MumfordTateTateForms.LU.S.TruncatedSeriesPolynomial ∧ MumfordTateTateForms.LU.S.TruncationLowPolynomialProperty) ∧ (AtomsStatement ∧ OrdStmt) ∧ SmallJetsStatement) ∧
    TameFramesAlongScalesExist ∧ ScaleDataExist ∧ PtStmt ∧ LocalDataExist₂ :=
  ⟨ground, cones, ⟨regs, hull⟩, ⟨sideOperationFacts_statement, more, und, ort, car⟩, ⟨nod, lift, deep⟩, ⟨whittakerProperty, bar, cp, cut, ats, smallJetsStatement_holds⟩, some⟩
end TranscendenceDegreeOne.Two
