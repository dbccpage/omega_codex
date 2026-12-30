import Gln.AutomorphicForms.GeneralLinear.Background.NearlyEquivalentForms

open NumberField IsDedekindDomain RamanujanSelberg Polynomial Filter Topology
open scoped Classical

noncomputable section
namespace GeneralLinearForms.PrimePowerMeans
open GeneralLinearForms.SatakeSystemBackground

def HeckeOperatorLinearity : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (n i : ℕ) (ϖ : (v.adicCompletion F)ˣ), Unif v ϖ → i ≤ n →
  IsLinearMap ℂ (hecke v (blockScalarDiagonal i ϖ) : (G F n → ℂ) → G F n → ℂ)

end GeneralLinearForms.PrimePowerMeans
