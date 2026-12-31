import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.RootCoordinates.WeylConjugation

open Matrix RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorRootCoordinates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions

theorem main : GeneralLinearForms.SpinorGroup.St_rel → GeneralLinearForms.SpinorGroup.St_row → GeneralLinearForms.SpinorGroup.AllLeviEmbeddingProperties → GeneralLinearForms.SpinorGroup.AllWeylElementProperties → GeneralLinearForms.SpinorGroup.St_nn → GeneralLinearForms.SpinorGroup.St_act :=
  fun _ hrow hmt hwi hnn _ _ _ _ =>
    ⟨fun h => lin h, fun x => rootCoordinates_action_torus_bracket x, fun i x => ⟨shortPart_blockCoordinates x, blk_eq hrow hmt hwi hnn i x⟩⟩

end GeneralLinearForms.Proofs₂.SpinorRootCoordinates
