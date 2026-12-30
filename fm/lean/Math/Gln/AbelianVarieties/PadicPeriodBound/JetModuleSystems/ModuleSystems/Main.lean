import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.Foundation
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.Main
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PrimePowerLengths.HeightSums

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
theorem valAll : ValStmt := valueStatement_holds moduleSystemLawsStatement_holds module_systems_all_laws_hold piecesStatement_holds
theorem foundation_values_and_moduleSystem_laws : FoundationStatement ∧ ValStmt ∧ ModuleSystemLawsStatement ∧ ModuleSystemIntoStatement ∧ DirectSumPiecesStatement ∧ GradingProjectionStatement ∧ GenericModularStatement ∧ LayerGroundStatement ∧ LimitLawsStatement :=
  ⟨foundationStatement_holds, valAll, moduleSystemLawsStatement_holds, mapsIntoStatement_holds, piecesStatement_holds, @gradingProjectionStatement_holds, module_systems_all_laws_hold, gradedStatement_holds, @limitLawsStatement_holds⟩

end JetModuleSystems
