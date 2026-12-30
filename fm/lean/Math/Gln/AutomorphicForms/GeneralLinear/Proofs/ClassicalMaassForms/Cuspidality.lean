import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.Adelisation

open NumberField RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.MaassCuspidality
open GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ClassicalForms

theorem main : AdelisationConstantTermDichotomy → AdelisationConstantTermOfCuspidal → ClassicalCuspidalImpliesAdelic := by
  intro h1 h2 _ n τ R N φ Φ hN hX hc hcu
  refine ⟨hX.1, fun i hi hin g => ?_⟩
  rcases h1 n τ R N φ Φ hX hc i hi hin g with h | ⟨σ, y, hy, he⟩
  · simp only [h]
    simp [avg]
  · rw [he]
    exact h2 n τ R N φ Φ hN hX hc hcu i hi hin σ y hy

end GeneralLinearForms.Proofs₂.MaassCuspidality
