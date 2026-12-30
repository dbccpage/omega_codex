import Gln.AutomorphicForms.GeneralLinear.Background.PairContinuationPole
import Gln.AutomorphicForms.GeneralLinear.Background.NearlyEquivalentForms
import Gln.AutomorphicForms.GeneralLinear.Background.FieldClasses
import Gln.AutomorphicForms.GeneralLinear.Background.SphericalAtRealPlace
import Gln.AutomorphicForms.GeneralLinear.WeakTransferTowers.Defs

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.DirichletMeans

def RefinedMultiplicityOne : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (f g : Form k) a b, Par f S a → Par g S b → (∀ v ∉ S, ∀ z ∈ a v + b v, ‖z‖ = 1) → (∃ v ∉ S, a v ≠ b v) →
  ∀ ε > 0, ∀ᶠ σ in 𝓝[>] (1 : ℝ), 2 / (f.n + g.n : ℝ) ^ 2 - ε ≤ (mean S (fun v => if (a v).sum = (b v).sum then 0 else 1) σ).re
def SysLaw : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)), ProductsExactOff S → ∀ (r : ℕ) (f : Fin r → Form k) (a : Fin r → Pl k → Multiset ℂ), (∀ i, Par (f i) S (a i) ∧ ∀ v ∉ S, ∀ z ∈ a i v, ‖z‖ = 1) →
  (∀ φ : (Fin r → ℂ) → ℂ, Continuous φ → ∃ c, Tendsto (mean S fun v => φ fun i => (a i v).sum) (𝓝[>] 1) (𝓝 c)) ∧
  ∀ e e' : Fin r → ℕ, ∃ m : ℕ, Tendsto (mean S fun v => ∏ i, (a i v).sum ^ e i * conj (a i v).sum ^ e' i) (𝓝[>] 1) (𝓝 m)

end GeneralLinearForms.DirichletMeans
