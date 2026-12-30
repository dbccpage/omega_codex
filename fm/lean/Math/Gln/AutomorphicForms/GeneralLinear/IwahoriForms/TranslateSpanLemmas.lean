import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TranslateSpanFunctional

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.IwahoriForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation

def St_keyS : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) ϖ (f : Form k) ψ₀ ξ x (i : ℕ) (c : ℂ) (t : v.adicCompletion k), Unif v ϖ → i ≤ f.n → InCuspidalClass f ψ₀ → InCuspidalClass f ξ → IsIwahoriFixed v ξ →
  (∀ φ ∈ spn {v} ψ₀, IsIwahoriFixed v φ → ip (IwahoriHeckeOperator₆ v ϖ i φ) ξ = c * ip φ ξ) → x ∈ spn {v} ψ₀ → t ≠ 0 → HasLevelAlong v (finitePlaceEmbedding v) t x →
  (∀ l ∈ KO v f.n, Uni (transposeInverse₃ l) → (∀ a b : Fin f.n, b < a → ‖l.val a b‖ < 1) → ∀ g, x (g * finitePlaceEmbedding v l) = x g) → (q v : ℂ) ^ (i * (f.n - i)) * ip (RightTranslationAt v (blockScalarDiagonal i ϖ) x) ξ = c * ip x ξ
def ExistsIwahoriAdjointEigenvector : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) ϖ (f : Form k) ψ₀ (c : ℕ → ℂ), Unif v ϖ → InCuspidalClass f ψ₀ → IsIwahoriFixed v ψ₀ → (∀ i, 0 < i → i ≤ f.n → IwahoriHeckeOperator₆ v ϖ i ψ₀ = c i • ψ₀) →
  ∃ ξ ∈ spn {v} ψ₀, InCuspidalClass f ξ ∧ IsIwahoriFixed v ξ ∧ ∀ i, 0 < i → i ≤ f.n → ∀ φ ∈ spn {v} ψ₀, IsIwahoriFixed v φ → ip (IwahoriHeckeOperator₆ v ϖ i φ) ξ = c i * ip φ ξ
def ExistsLeftInvariantLocalFunction : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) ϖ (f : Form k) ψ₀ ξ (c : ℕ → ℂ), Unif v ϖ → InCuspidalClass f ψ₀ → ξ ∈ spn {v} ψ₀ → InCuspidalClass f ξ → IsIwahoriFixed v ξ → (∀ i, 0 < i → i ≤ f.n → c i ≠ 0) →
  (∀ i, 0 < i → i ≤ f.n → ∀ φ ∈ spn {v} ψ₀, IsIwahoriFixed v φ → ip (IwahoriHeckeOperator₆ v ϖ i φ) ξ = c i * ip φ ξ) → ∃ F : GL (Fin f.n) (v.adicCompletion k) → ℂ,
  (∀ y g, Uni y → F (y * g) = F g) ∧ (∀ d g, (∀ i, ‖(d i : v.adicCompletion k)‖ = 1) → F (dg d * g) = F g) ∧ (∀ i, 0 < i → i ≤ f.n → ∀ g, (q v : ℂ) ^ (i * (f.n - i)) * F (blockScalarDiagonal i ϖ * g) = c i * F g) ∧
  (∀ m : GL (Fin f.n) (v.adicCompletion k) →₀ ℂ, (∀ g, m.sum (fun x a => a * ξ (g * finitePlaceEmbedding v x)) = 0) → m.sum (fun x a => a * F x) = 0) ∧
  ∀ m : GL (Fin f.n) (v.adicCompletion k) →₀ ℂ, IsIwahoriFixed v (fun g => m.sum fun x a => a * ξ (g * finitePlaceEmbedding v x)) → m.sum (fun x a => a * F x) = ip (fun g => m.sum fun x a => a * ξ (g * finitePlaceEmbedding v x)) ξ
def BorelEquivarianceOfTorusLaw : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) ϖ (n : ℕ) (α : List ℂ) (F : GL (Fin n) (v.adicCompletion k) → ℂ), Unif v ϖ → α.length = n → (0 : ℂ) ∉ α → (∀ y g, Uni y → F (y * g) = F g) →
  (∀ d g, (∀ i, ‖(d i : v.adicCompletion k)‖ = 1) → F (dg d * g) = F g) → (∀ i, 0 < i → i ≤ n → ∀ g, (q v : ℂ) ^ (i * (n - i)) * F (blockScalarDiagonal i ϖ * g) = ((√(q v) ^ (i * (n - i)) : ℝ) * (α.take i).prod) * F g) → Ind (chU v α) F

end GeneralLinearForms.IwahoriForms
