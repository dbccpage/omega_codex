import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.MaassParameter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.MaassJacquetShalika
open GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms

theorem main : MaassFormGivesAdelicEigenform → SphericalImpliesMaassJacquetShalika := by
  intro hgot hSph _ n N l φ hM
  obtain ⟨-, -, f, S, a, -, -, -, hE, hτ⟩ := hgot n N l φ hM
  exact hSph ℚ (algebraMap ℚ ℂ) f l hE (hτ _).1 (hτ _).2

end GeneralLinearForms.Proofs₂.MaassJacquetShalika
