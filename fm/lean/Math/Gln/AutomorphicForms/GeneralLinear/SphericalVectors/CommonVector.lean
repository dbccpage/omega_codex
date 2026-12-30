import Gln.AutomorphicForms.GeneralLinear.LocalIntertwining.IntertwiningOperator
import Gln.AutomorphicForms.GeneralLinear.Background.TransferHypotheses

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.SphericalVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction

def KeepsSatakeParametersAndLevels {k : Type} [Field k] [NumberField k] {n : ℕ} (v : Pl k) (p φ : G k n → ℂ) : Prop := (∀ a, Sat v p a → Sat v φ a) ∧ ∀ ε, Lvl {v} ε p → Lvl {v} ε φ

def St_rel : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (v : Pl k) (p p' : G k n → ℂ), (∀ m : GL (Fin n) (v.adicCompletion k) →₀ ℂ, aJ v m p = 0 → aJ v m p' = 0) → KeepsSatakeParametersAndLevels v p p'
def TranslateSpanKeepsParameters : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (S : Finset (Pl k)) (φ ψ : G k n → ℂ), ψ ∈ spn S φ → ∀ u ∉ S, KeepsSatakeParametersAndLevels u φ ψ
def ClassHasFormOfLevel : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (g : Form k), Eigen g → ((∃ a, Sat v g.φ a) ∨ ∃ ε > 0, Lvl {v} ε g.φ) → ∃ φ, InCuspidalClass g φ ∧ KeepsSatakeParametersAndLevels v g.φ φ
def St_cst : Prop := ∀ (k : Type) [Field k] [NumberField k] (f g : Form k), SameF f g → ∃ h : g.n = f.n, ∀ p : G k g.n → ℂ, InCuspidalClass g p → InCuspidalClass f (fun x => p (h ▸ x))
def St_mv : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) p φ, InCuspidalClass f p → InCuspidalClass f φ → ∃ φ' ∈ spn {v} φ, InCuspidalClass f φ' ∧ KeepsSatakeParametersAndLevels v p φ' ∧ ∀ u ≠ v, KeepsSatakeParametersAndLevels u φ φ'
def St_all : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (f : Form k) (T : Finset (Pl k)) (p : Pl k → G k f.n → ℂ) φ, InCuspidalClass f φ → (∀ v ∈ T, InCuspidalClass f (p v)) →
  ∃ φ' ∈ spn T φ, InCuspidalClass f φ' ∧ (∀ v ∈ T, KeepsSatakeParametersAndLevels v (p v) φ') ∧ ∀ u ∉ T, KeepsSatakeParametersAndLevels u φ φ'

end GeneralLinearForms.SphericalVectors
