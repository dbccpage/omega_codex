import Gln.AutomorphicForms.GeneralLinear.TemperedCorollaries.TotallyRealFields
import Gln.AutomorphicForms.GeneralLinear.Proofs.TemperedEverywhere.Conclusions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedCorollaries_EvT
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.TemperedEverywhere_ends

theorem main : WhittakerExponentBound.St_t10 → SaturatedPlaceSets.St_sat → TemperedEverywhere.St_ev → BoundedCoefficients.St_bd → ExactTransfers.ExactTransferImplications → ExactTransfers.AdditivityOfAdditiveExponents → TemperedCorollaries.TotallyRealTemperednessStatement := by
  intro t10 sat ev bd pl aS h0 k _ _ h
  have hw : WPr k := wpr fun S => by
    obtain ⟨S', h1, h2⟩ := sat k S
    exact ⟨S', h1, (h0 k).2 (fun _ h1 _ => h1 k (Or.inl h)) S' h2⟩
  have h1 : WhittakerExponentBound.T1F k := fun v f δ α => t10 h0 k v f δ α
  exact ⟨bd k hw h1, fun hT => ⟨ev k hw h1 (hT k), (pl k hw h1 (hT k)).1, (pl k hw h1 (hT k)).2.1, fun hS => (pl k hw h1 (hT k)).2.2 (aS k (hS k))⟩⟩

end GeneralLinearForms.Proofs₂.TemperedCorollaries_EvT
