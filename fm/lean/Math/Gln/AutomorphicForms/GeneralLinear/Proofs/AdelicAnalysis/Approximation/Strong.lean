import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Approximation.Discreteness

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicStrongApproximation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

theorem main : St_bas → St_box → St_sa := by
  intro hb _ k _ _
  exact ⟨uniq (hb k), meas (hb k), bdd, interior_D0_nonempty (hb k), dense (hb k), fun K hK => fin (hb k) K hK⟩

end GeneralLinearForms.Proofs₂.AdelicStrongApproximation
