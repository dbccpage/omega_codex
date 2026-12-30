import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.SphericalWithoutEigenform

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalEigenform
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalMaassForms

theorem s0 {F : Type} [Field F] [NumberField F] (f : Form F) : SatOn ∅ f fun _ => 0 := fun v hv => absurd hv (by simp)

theorem main : TotallyRealSphericalEigenform → SphericalBoundWithoutEigenform := by
  intro er sp F _ _ _ τ f l hR hI
  obtain ⟨g, _, hE, _, hIg, hRg⟩ := er F f ∅ (fun _ => 0) τ l (s0 f) hI hR
  exact sp F τ g l hE hRg hIg

end GeneralLinearForms.Proofs₂.SphericalEigenform
