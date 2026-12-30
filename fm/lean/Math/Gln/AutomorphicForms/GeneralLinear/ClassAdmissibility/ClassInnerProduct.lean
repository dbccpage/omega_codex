import Gln.AutomorphicForms.GeneralLinear.WhittakerRays.Statement
import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.SphericalSquareEstimates
import Gln.AutomorphicForms.GeneralLinear.KernelsHeckeCharacters.SmoothingKernels

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ClassAdmissibility
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

def ad {H : Type} [Group H] (μ : H →₀ ℂ) : H →₀ ℂ := (μ.mapDomain (·⁻¹)).mapRange conj (map_zero _)

def ClassRightTranslate : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (f : Form k) φ x, InCuspidalClass f φ → InCuspidalClass f fun g => φ (g * x)
def ClassFiniteTranslateCombination : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (f : Form k) φ (S : Finset (Pl k)) (μ : G k f.n →₀ ℂ), InCuspidalClass f φ → (∀ y ∈ μ.support, IsTrivialOffPlaces S y) →
  act μ φ ≠ 0 → InCuspidalClass f (act μ φ)
def ClassInnerProductProperties : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (f : Form k) φ ψ, InCuspidalClass f φ → InCuspidalClass f ψ → (∀ y, Integrable (fun g => φ (g * y) * conj (ψ g)) (mu0 k f.n)) ∧
  (∀ y, ip (fun g => φ (g * y)) ψ = ip φ fun g => ψ (g * y⁻¹)) ∧ ip φ φ ≠ 0
def ClassInnerProductAdjoint : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (f : Form k) φ ψ (μ : G k f.n →₀ ℂ), InCuspidalClass f φ → InCuspidalClass f ψ → ip (act μ φ) ψ = ip φ (act (ad μ) ψ)
def St_eM : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (S : Finset (Pl k)) (M M' : (Ad k)ˣ), ∃ ε : G k n →₀ ℂ, (∀ y ∈ ε.support, Near S 0 M y) ∧
  (∀ F : G k n → ℂ, Lev S M' F → Lev S M (act ε F) ∧ act (ad ε) F = act ε F) ∧ ∀ F : G k n → ℂ, Lev S M F → act ε F = F
def St_no : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (f : Form k) φ ψ, InCuspidalClass f φ → InCuspidalClass f ψ → ∃ x, ip (fun g => φ (g * x)) ψ ≠ 0
def LevelPreservingAnnihilation : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (S : Finset (Pl k)) (f : Form k) φ ψ M (μ : G k f.n →₀ ℂ), InCuspidalClass f φ → InCuspidalClass f ψ → (∀ y ∈ μ.support, IsTrivialOffPlaces S y) →
  (∀ F, Lev S M F → Lev S M (act μ F)) → (∀ φ' ∈ spn S φ, Lev S M φ' → act μ φ' = 0) → Lev S M ψ → act μ ψ = 0

end GeneralLinearForms.ClassAdmissibility
