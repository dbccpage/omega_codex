import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ScalarTranslation
import Gln.AutomorphicForms.GeneralLinear.Background.DiagonalCharacterForms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.IwahoriForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation

section
variable {k : Type} [Field k] [NumberField k] (v : Pl k)
def IwX (t : v.adicCompletion k) (ξ : ℕ → (v.adicCompletion k)ˣ →* ℂˣ) {n : ℕ} (φ : G k n → ℂ) : Prop := ∀ x ∈ KO v n, ∀ d : Fin n → (v.adicCompletion k)ˣ, (∀ a, x.val a a = d a) → (∀ a b, b < a → ‖x.val a b‖ ≤ ‖t‖) →
  ∀ y, φ (y * finitePlaceEmbedding v x) = ((∏ a : Fin n, ξ a (d a) : ℂˣ) : ℂ) * φ y
def IsUnitaryCharactersOfLevel (t : v.adicCompletion k) (ξ : ℕ → (v.adicCompletion k)ˣ →* ℂˣ) : Prop := t ≠ 0 ∧ ‖t‖ < 1 ∧ (∀ a (x : (v.adicCompletion k)ˣ), ‖x.val - 1‖ ≤ ‖t‖ → ξ a x = 1) ∧ ∀ a (x : (v.adicCompletion k)ˣ), ‖x.val‖ = 1 → ‖((ξ a x : ℂˣ) : ℂ)‖ = 1
end

def TriangularCharacterEigenvector : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) ϖ (n r : ℕ) (ξ : ℕ → (v.adicCompletion k)ˣ →* ℂˣ) (φ : G k n → ℂ) (e : ℕ → ℂ), Unif v ϖ → 0 < r → φ ≠ 0 → IwX v (ϖ.val ^ r) ξ φ → (∀ i, 0 < i → i ≤ n → IsUOperatorEigenfunction v i φ (e i)) →
  ∃ (r' : ℕ) (ξ' : ℕ → (v.adicCompletion k)ˣ →* ℂˣ) (c : ℕ → ℂ), (∀ a < n, ξ' a = ξ a) ∧ IsUnitaryCharactersOfLevel v (ϖ.val ^ r') ξ' ∧ IwX v (ϖ.val ^ r') ξ' φ ∧ ∀ i, 0 < i → i ≤ n → IwahoriHeckeOperator₆ v ϖ i φ = c i • φ ∧ ‖c i‖ = ‖e i‖
def ExistsTriangularEigenvectorOfLevel : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) ϖ (f : Form k) (r : ℕ) ξ (α : List ℂ), Unif v ϖ → HasDiagonalCharacterExponents v f r ξ α → ∃ (r' : ℕ) (ξ' : ℕ → (v.adicCompletion k)ˣ →* ℂˣ) (ψ₀ : G k f.n → ℂ) (c : ℕ → ℂ),
  (∀ a < f.n, ξ' a = ξ a) ∧ IsUnitaryCharactersOfLevel v (ϖ.val ^ r') ξ' ∧ InCuspidalClass f ψ₀ ∧ IwX v (ϖ.val ^ r') ξ' ψ₀ ∧ ∀ i, 0 < i → i ≤ f.n → IwahoriHeckeOperator₆ v ϖ i ψ₀ = c i • ψ₀ ∧ ‖c i‖ = √(q v) ^ (i * (f.n - i)) * ‖(α.take i).prod‖
def CharacterAgreesOnUnits : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) ϖ t (ξ : (v.adicCompletion k)ˣ →* ℂˣ), IsUniformiserAndLevel v ϖ t → (∀ x : (v.adicCompletion k)ˣ, ‖x.val - 1‖ ≤ ‖t‖ → ξ x = 1) → ∃ ξ₀ : CharactersOfLevelTrivialAt v ϖ t, ∀ x : (v.adicCompletion k)ˣ, ‖x.val‖ = 1 → ξ₀.1 x = ξ x

def St_vPt : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) φ (t : (v.adicCompletion k)ˣ), InCuspidalClass f φ →
  FiniteDimensional ℂ (Submodule.span ℂ {ψ | ψ ∈ spn {v} φ ∧ HasLevelAlong v (finitePlaceEmbedding v) t.val ψ})
def CharacterIwahoriOperatorPreserves : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) ϖ t ξ (i : ℕ) (F : G k n → ℂ), Unif v ϖ → IsUnitaryCharactersOfLevel v t ξ → i ≤ n → IwX v t ξ F → IwX v t ξ (IwahoriHeckeOperator₆ v ϖ i F) ∧ IwahoriHeckeOperator₆ v ϖ i F ∈ spn {v} F
def CharacterIwahoriOperatorsCommute : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) ϖ t ξ (i j : ℕ) (F : G k n → ℂ), Unif v ϖ → IsUnitaryCharactersOfLevel v t ξ → i ≤ n → j ≤ n → IwX v t ξ F → IwahoriHeckeOperator₆ v ϖ i (IwahoriHeckeOperator₆ v ϖ j F) = IwahoriHeckeOperator₆ v ϖ j (IwahoriHeckeOperator₆ v ϖ i F)
def IwahoriCharacterEigenform : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) ϖ t ξ (f : Form k) ψ₀ (c : ℕ → ℂ), Unif v ϖ → IsUnitaryCharactersOfLevel v t ξ → InCuspidalClass f ψ₀ → IwX v t ξ ψ₀ → (∀ i, 0 < i → i ≤ f.n → IwahoriHeckeOperator₆ v ϖ i ψ₀ = c i • ψ₀) →
  ∃ ζ ∈ spn {v} ψ₀, InCuspidalClass f ζ ∧ IwX v t ξ ζ ∧ ∀ i, 0 < i → i ≤ f.n → ∀ φ ∈ spn {v} ψ₀, IwX v t ξ φ → ip (IwahoriHeckeOperator₆ v ϖ i φ) ζ = c i * ip φ ζ
def St_keyX : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) ϖ t ξ (f : Form k) ψ₀ ζ x (i : ℕ) (c : ℂ) (t' : v.adicCompletion k), Unif v ϖ → IsUnitaryCharactersOfLevel v t ξ → i ≤ f.n → InCuspidalClass f ψ₀ → InCuspidalClass f ζ → IwX v t ξ ζ →
  (∀ φ ∈ spn {v} ψ₀, IwX v t ξ φ → ip (IwahoriHeckeOperator₆ v ϖ i φ) ζ = c * ip φ ζ) → x ∈ spn {v} ψ₀ → t' ≠ 0 → HasLevelAlong v (finitePlaceEmbedding v) t' x →
  (∀ l ∈ KO v f.n, Uni (transposeInverse₃ l) → (∀ a b : Fin f.n, b < a → ‖l.val a b‖ ≤ ‖t‖) → ∀ g, x (g * finitePlaceEmbedding v l) = x g) → (q v : ℂ) ^ (i * (f.n - i)) * ip (RightTranslationAt v (blockScalarDiagonal i ϖ) x) ζ = c * ip x ζ
def IwahoriCharacterTorusAction : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) ϖ t ξ (f : Form k) ψ₀ ζ (c : ℕ → ℂ), Unif v ϖ → IsUnitaryCharactersOfLevel v t ξ → InCuspidalClass f ψ₀ → ζ ∈ spn {v} ψ₀ → InCuspidalClass f ζ → IwX v t ξ ζ → (∀ i, 0 < i → i ≤ f.n → c i ≠ 0) →
  (∀ i, 0 < i → i ≤ f.n → ∀ φ ∈ spn {v} ψ₀, IwX v t ξ φ → ip (IwahoriHeckeOperator₆ v ϖ i φ) ζ = c i * ip φ ζ) → ∃ F : GL (Fin f.n) (v.adicCompletion k) → ℂ,
  (∀ y g, Uni y → F (y * g) = F g) ∧ (∀ d g, (∀ i, ‖(d i : v.adicCompletion k)‖ = 1) → F (dg d * g) = ((∏ a : Fin f.n, ξ a (d a) : ℂˣ) : ℂ) * F g) ∧ (∀ i, 0 < i → i ≤ f.n → ∀ g, (q v : ℂ) ^ (i * (f.n - i)) * F (blockScalarDiagonal i ϖ * g) = c i * F g) ∧
  (∀ m : GL (Fin f.n) (v.adicCompletion k) →₀ ℂ, (∀ g, m.sum (fun x a => a * ζ (g * finitePlaceEmbedding v x)) = 0) → m.sum (fun x a => a * F x) = 0) ∧
  ∀ m : GL (Fin f.n) (v.adicCompletion k) →₀ ℂ, IwX v t ξ (fun g => m.sum fun x a => a * ζ (g * finitePlaceEmbedding v x)) → m.sum (fun x a => a * F x) = ip (fun g => m.sum fun x a => a * ζ (g * finitePlaceEmbedding v x)) ζ
def PrincipalSeriesOfTorusActions : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) ϖ t (n : ℕ) (L : List (CharactersOfLevelTrivialAt v ϖ t × ℂ)) (F : GL (Fin n) (v.adicCompletion k) → ℂ), IsUniformiserAndLevel v ϖ t → L.length = n → (∀ x ∈ L, x.2 ≠ 0) → (∀ y g, Uni y → F (y * g) = F g) →
  (∀ d g, (∀ i, ‖(d i : v.adicCompletion k)‖ = 1) → F (dg d * g) = (∏ a : Fin n, (((L.getD a (1, 1)).1.1 (d a) : ℂˣ) : ℂ)) * F g) →
  (∀ i, 0 < i → i ≤ n → ∀ g, (q v : ℂ) ^ (i * (n - i)) * F (blockScalarDiagonal i ϖ * g) = ((√(q v) ^ (i * (n - i)) : ℝ) * ((L.map Prod.snd).take i).prod) * F g) → Ind (chL L) F
def St_embX : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) t ξ (f : Form k) ζ (F : GL (Fin f.n) (v.adicCompletion k) → ℂ), IsUnitaryCharactersOfLevel v t ξ → InCuspidalClass f ζ → IwX v t ξ ζ →
  (∀ m : GL (Fin f.n) (v.adicCompletion k) →₀ ℂ, IwX v t ξ (fun g => m.sum fun x a => a * ζ (g * finitePlaceEmbedding v x)) → m.sum (fun x a => a * F x) = ip (fun g => m.sum fun x a => a * ζ (g * finitePlaceEmbedding v x)) ζ) →
  ∀ m : GL (Fin f.n) (v.adicCompletion k) →₀ ℂ, (∀ g, m.sum (fun x a => a * F (g * x)) = 0) → ∀ g, m.sum (fun x a => a * ζ (g * finitePlaceEmbedding v x)) = 0
def PrincipalSeriesOfRamifiedExponents : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) ϖ (f : Form k) (r : ℕ) ξ (α : List ℂ), Unif v ϖ → HasDiagonalCharacterExponents v f r ξ α → ∃ (t : v.adicCompletion k) (L : List (CharactersOfLevelTrivialAt v ϖ t × ℂ)), IsUniformiserAndLevel v ϖ t ∧ HasFullPrincipalSeriesRelations f L ∧
  ∀ i < f.n, (∀ x : (v.adicCompletion k)ˣ, Valued.v x.val = 1 → (L.getD i (1, 1)).1.1 x = ξ i x) ∧ ‖(L.getD i (1, 1)).2‖ = ‖α.getD i 1‖

end GeneralLinearForms.IwahoriForms
