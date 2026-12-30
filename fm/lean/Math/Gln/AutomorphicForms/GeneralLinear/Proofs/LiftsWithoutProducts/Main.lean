import Gln.AutomorphicForms.GeneralLinear.LiftsWithoutProducts.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.TemperedEverywhere.Conclusions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LiftsWithoutProducts_Thm
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.TemperedEverywhere_ends

theorem main : WhittakerExponentBound.St_cS → ProductsFromTransfers.St_Ev → TemperedEverywhere.St_EvA → ExactTransfers.AllFieldsExactTransfer → BoundedCoefficients.St_Bd → LiftsWithoutProducts.WeakLiftInductionConsequencesHold → LiftsWithoutProducts.St_Thm := by
  intro cS Ev evA plA bd wk h0 hW
  have hE : FieldsBelow.TransfersInClass fun _ _ _ => True := fun k K _ _ _ _ _ _ _ => (wk k K (hW k K).1 (hW k K).2).2
  have tow := Ev h0 (fun _ _ _ => True) ⟨fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ => trivial⟩ hE
  refine ⟨fun k _ _ => ⟨wpr fun S => ?_, bd.2.2 h0 hE k, fun hT => ⟨(evA h0 hT hE).1 k, fun hS => (plA h0 hT hS hE).1 k⟩⟩,
    fun hT k₀ _ _ h k _ _ => ⟨(evA h0 hT hE).2 k₀ h k, fun hS => ((plA h0 hT hS hE).2 k₀ h k).2⟩⟩
  obtain ⟨N, S₁, _, h1, -, -, h2, -⟩ := sets cS k k S ∅
  exact ⟨S₁, h1, tow.2.1 k trivial N S₁ h2⟩

end GeneralLinearForms.Proofs₂.LiftsWithoutProducts_Thm
