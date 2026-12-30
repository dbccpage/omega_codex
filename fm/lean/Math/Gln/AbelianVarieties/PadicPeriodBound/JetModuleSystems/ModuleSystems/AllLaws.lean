import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.GenericModuleLaws
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.Saturation
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.MapsInto
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.PiecesAssembly
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PrimePowerLengths.MostPlaces
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PrimePowerLengths.Main
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PrimePowerLengths.HeightComparison
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Truncation.Main
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Truncation.Cones

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
theorem moduleSystemLawsStatement_holds : ModuleSystemLawsStatement := fun _ _ _ _ _ S => S.laws S.asymptoticCondition_blockDiagonal_iff
theorem module_systems_all_laws_hold : GenericModularStatement := genM moduleSystemLawsStatement_holds
theorem piecesStatement_holds : DirectSumPiecesStatement := piecesStatement_of_moduleSystemLaws moduleSystemLawsStatement_holds
theorem foundationStatement_of_evaluation (hS : FourthFoundationStatement) (hE : EvStmt) : FoundationStatement := foundationStatement_of_component_statements @lengthModuleStatement_holds height_comparison_holds (primePowerLengths_laws @lengthModuleStatement_holds @gradingProjectionStatement_holds) (primePowerLengths_at_most_places gradedStatement_holds) hS cutProperty_holds hE
theorem moduleSystem_all_laws : ModuleSystemLawsStatement ∧ ModuleSystemIntoStatement ∧ DirectSumPiecesStatement ∧ GradingProjectionStatement ∧ GenericModularStatement ∧ LayerGroundStatement ∧ LimitLawsStatement ∧ (FourthFoundationStatement → EvStmt → FoundationStatement) :=
  ⟨moduleSystemLawsStatement_holds, mapsIntoStatement_holds, piecesStatement_holds, @gradingProjectionStatement_holds, module_systems_all_laws_hold, gradedStatement_holds, @limitLawsStatement_holds, foundationStatement_of_evaluation⟩

end JetModuleSystems
