import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CommutingPlaces
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.UnipotentFolding
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.PlaceEmbedding

open Filter Complex RamanujanSelberg Matrix MeasureTheory

namespace GeneralLinearForms.Proofs₂.FunctionalEquationTransfer
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ArchimedeanWhittaker

theorem main : ArchimedeanWhittakerIntegrals.WhittakerTypeRightTranslate → DistinctPlacesCommute → FunctionalEquationAdelicTranslates := by
  intro hw _ k _ _ 𝕜 _ _ _ μ ι _ A n i kL kR v hμ hv g'
  obtain ⟨x₀, h, rfl, hc⟩ := GeneralLinearForms.Proofs₂.RealCapelliEigenvalues.split A i g'
  intro a Ψ g
  have h1 : FEk μ (MonoidHom.id _) kL kR (fun x : GL (Fin n) 𝕜 => v (g * h * jA A i x)) := by
    intro a Ψ g₀
    have := hv a Ψ (g * h * jA A i g₀)
    simpa only [MonoidHom.id_apply, map_mul, mul_assoc] using this
  have h2 := ((hw 𝕜 μ hμ.1 n 0 _ x₀).2 kL kR h1) a Ψ 1
  have e : ∀ x : GL (Fin n) 𝕜, v (g * jA A i x * (h * jA A i x₀)) = v (g * h * jA A i (1 * x * x₀)) := by
    intro x
    rw [one_mul, map_mul, mul_assoc g, ← mul_assoc (jA A i x), ← hc x]
    simp only [mul_assoc]
  simp only [e]
  simpa only [MonoidHom.id_apply] using h2

end GeneralLinearForms.Proofs₂.FunctionalEquationTransfer
