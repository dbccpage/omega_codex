import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.One
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Endomorphisms.Main
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Discs.CupProduct
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaEmbedding.Flatness
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaEmbedding.Relations
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaEmbedding.DimensionAndSpan
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Projection.FlatMatrix
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Projection.ChangeOfLift
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ComplexFibre.Cohomology
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CompletedBase.FlatFrame
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.AdicCompletion.CompletedRing
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.AdicCompletion.FrobeniusLift
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.AdicCompletion.Naturality
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.AdicCompletion.Uniqueness
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.TaylorShifts.ShiftsOfMaps
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.TaylorShifts.CongruentMaps
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CechCohomology.NumberField
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CechCohomology.TorsionFree
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Derivations.Main
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Derivations.FieldOfDefinition
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Derivations.HeatEquation
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Derivations.BasePointFreeTuples
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Assembly.Frobenius

open MumfordTateTateForms.LG.LevelRing
namespace PeriodBoundSiegelFamilies

theorem shape : ShapeRow := shapeRow_of stk
theorem sheets : MinimalPolynomialRootsAreSheets := minimalPolynomialRootsAreSheets_of brgRow
theorem heat : HeatRow := heatRow_of stk
theorem der : DerRow := derRow_of brgRow
theorem dim : DimRow := dimRow_of stk preRow shape
theorem span : SpanRow := spanRow_of stk rieRow_of sup preRow shape
theorem rel : RelRow := relRow_of dim span
theorem chow : ChowRow := chowRow_of torus
theorem fl : FlRow := flRow_of stk brgRow dim span
theorem hq : SiegelFamiliesDef3 := hqRow_of stk brgRow der rel fl (hc1Row_of stk preRow heat span) (hc2Row_of stk preRow heat)
theorem tf : TfRow := tfRow_of fieldRow der hq
theorem tup : TupRow := tupRow_of heat span
theorem fld : FldRow := fldRow_of stk heat span rel chow tup
theorem uni : UniRow := uniRow_of addRow_of tayRow_of
theorem ex : ExRow := exRow_of addRow_of tayRow_of
theorem nat : NatRow := natRow_of expRow_of uni
theorem mul : MulRow := mulRow_of expRow_of addRow_of uni ex
theorem dsc (h : SiegelFamiliesDef5) : DscRow := dscRow_of fieldRow preRow sheets ex horRow_of mul hatRow_of liftRow_of der h tf
theorem endo (h : SiegelFamiliesDef5) : EndRow := endRow_of stk chow ex nat hatRow_of liftRow_of heat der span rel h tf

end PeriodBoundSiegelFamilies
