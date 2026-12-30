import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.UnramifiedPrincipalSeries
import Gln.AutomorphicForms.GeneralLinear.SphericalZetaIntegral.ZetaIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.SphericalVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining

def St_vec : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) (c : k) (L : List ℂ) (t₁ : v.adicCompletion k) p (F : GL (Fin f.n) (v.adicCompletion k) → ℂ), c ≠ 0 → L.length = f.n → (0 : ℂ) ∉ L → t₁ ≠ 0 → ‖t₁‖ < 1 →
  InCuspidalClass f p → IsInducedModelOf v (IwahoriForms.chU v L) p (E0 v t₁ (IwahoriForms.chU v L)) → IsInducedOfLevel v L t₁ F → PrincipalSeriesWhittakerFunction v c F 1 ≠ 0 → ∃ φ ∈ spn {v} p, InCuspidalClass f φ ∧ ∀ m : GL (Fin f.n) (v.adicCompletion k) →₀ ℂ, act m F = 0 → aJ v m φ = 0
def SatakeParametersOfInducedRelations : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (β : Fin n → ℂ) (φ : G k n → ℂ), β ∈ Tor n → (∀ m : GL (Fin n) (v.adicCompletion k) →₀ ℂ, act m (Sph v β) = 0 → aJ v m φ = 0) → Sat v φ (Finset.univ.val.map β)

end GeneralLinearForms.SphericalVectors
