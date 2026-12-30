import Gln.AutomorphicForms.GeneralLinear.Background.SphericalAtRealPlace

open NumberField RamanujanSelberg

namespace GeneralLinearForms.SatakeSystemBackground

def LastSphT : Prop := ∀ (k : Type) [Field k] [NumberField k] (τ : k →+* ℂ) (f : Form k) (l : Multiset ℂ), HasInfinitesimalCharacter τ f.φ l → SphericalAt τ f →
  (Eigen f ∧ f.Tempered ∨ ∀ g : Form k, g.n = f.n → g.Tempered) → ∀ z ∈ l, z.re = 0

end GeneralLinearForms.SatakeSystemBackground
