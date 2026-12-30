import Gln.Functoriality.SmallRank.LFunctions.UnitarySections.AveragedWhittakerFunction
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.CartanBruhatDecomposition
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
theorem T22b_of_TIwa (hI : IwasawaPropertiesAll) : LocalZetaConstantNonzeroAll := fun E _ _ _ n v ψ hn hok 𝔉 𝒲 =>
  Sec.localZetaConstantNonzero_of_cutoff (hI E n v ψ hn hok) hn hok 𝔉 𝒲 stSecCutG stSecPsiCut
end UnitaryLift
