import Gln.AutomorphicForms.GeneralLinear.KernelsHeckeCharacters.PrescribedLocalBehaviour

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.KernelsHeckeCharacters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GammaMultiplicativity

def logAbsInfinitePlaces {k : Type} [Field k] [NumberField k] (x : k) : InfinitePlace k → ℝ := fun w => Real.log (w x)

def PlacesSeparatingRootsOfUnity : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k), ∃ T : Finset (Pl k), v ∉ T ∧ ∀ ζ : k, (∃ n : ℕ, 0 < n ∧ ζ ^ n = 1) → (∀ u ∈ T, u.valuation k (ζ - 1) < 1) → ζ = 1
def CongruenceUnitsGenerators : Prop := ∀ (k : Type) [Field k] [NumberField k] (T : Finset (Pl k)), (∀ ζ : k, (∃ n : ℕ, 0 < n ∧ ζ ^ n = 1) → (∀ u ∈ T, u.valuation k (ζ - 1) < 1) → ζ = 1) →
  ∃ (s : ℕ) (e : Fin s → k), (∀ j, SU ∅ (e j) ∧ ∀ u ∈ T, u.valuation k (e j - 1) < 1) ∧ LinearIndependent ℝ (fun j => logAbsInfinitePlaces (e j)) ∧
    ∀ x : k, SU ∅ x → (∀ u ∈ T, u.valuation k (x - 1) < 1) → ∃ n : Fin s → ℤ, x = ∏ j, e j ^ n j
def ArchimedeanCharacterCancelsOnUnits : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (ξ : (v.adicCompletion k)ˣ →* ℂˣ) (N : ℕ), 0 < N → ξ ^ N = 1 → ∃ (T : Finset (Pl k)) (L : (InfinitePlace k → ℝ) →ₗ[ℝ] ℝ), v ∉ T ∧
  ∀ (x : k) (y : (v.adicCompletion k)ˣ), y.val = algebraMap k (v.adicCompletion k) x → SU ∅ x → (∀ u ∈ T, u.valuation k (x - 1) < 1) → ((ξ y : ℂˣ) : ℂ) * exp (I * L (logAbsInfinitePlaces x)) = 1
def LocalCharacterExtendsOfCancellation : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (ξ : (v.adicCompletion k)ˣ →* ℂˣ) (N : ℕ) (t : v.adicCompletion k) (T : Finset (Pl k)) (L : (InfinitePlace k → ℝ) →ₗ[ℝ] ℝ), 0 < N → ξ ^ N = 1 → t ≠ 0 →
  (∀ x : (v.adicCompletion k)ˣ, ‖x.val - 1‖ ≤ ‖t‖ → ξ x = 1) → v ∉ T →
  (∀ (x : k) (y : (v.adicCompletion k)ˣ), y.val = algebraMap k (v.adicCompletion k) x → SU ∅ x → (∀ u ∈ T, u.valuation k (x - 1) < 1) → ((ξ y : ℂˣ) : ℂ) * exp (I * L (logAbsInfinitePlaces x)) = 1) →
  ∃ θ : (Ad k)ˣ →* ℂ, IsChar θ ∧ ∀ x, cu θ v x = ((ξ x : ℂˣ) : ℂ)

end GeneralLinearForms.KernelsHeckeCharacters
