import Gln.AutomorphicForms.GeneralLinear.LabelledPrincipalSeries.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.IwahoriForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries

def FiniteRepresentativesModUnits : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) ϖ t, IsUniformiserAndLevel v ϖ t → ∃ R : Finset (v.adicCompletion k)ˣ, ∀ x : (v.adicCompletion k)ˣ, ∃ r ∈ R, ∃ (j : ℤ) (y : (v.adicCompletion k)ˣ),
  ‖y.val - 1‖ ≤ ‖t‖ ∧ x = ϖ ^ j * r * y
def LocalCharactersFiniteUnitary : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) ϖ t, IsUniformiserAndLevel v ϖ t → Finite (CharactersOfLevelTrivialAt v ϖ t) ∧ ∀ (ξ : CharactersOfLevelTrivialAt v ϖ t) x, ‖((ξ.1 x : ℂˣ) : ℂ)‖ = 1
def FiniteOrderCharacterGlobalises : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] (v : Pl k) (ξ : (v.adicCompletion k)ˣ →* ℂˣ) (N : ℕ) (t : v.adicCompletion k), 0 < N → ξ ^ N = 1 → t ≠ 0 →
  (∀ x : (v.adicCompletion k)ˣ, ‖x.val - 1‖ ≤ ‖t‖ → ξ x = 1) → ∃ θ : (Ad k)ˣ →* ℂ, IsChar θ ∧ ∀ x, cu θ v x = ((ξ x : ℂˣ) : ℂ)
def LocalCharactersFromHeckeCharacters : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] (v : Pl k) ϖ t, IsUniformiserAndLevel v ϖ t → Finite (CharactersOfLevelTrivialAt v ϖ t) ∧ ∀ ξ : CharactersOfLevelTrivialAt v ϖ t, ∃ θ : (Ad k)ˣ →* ℂ, IsChar θ ∧ ∀ x, cu θ v x = ((ξ.1 x : ℂˣ) : ℂ)

def TwistIsCuspForm : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (φ : G k n → ℂ) (θ : (Ad k)ˣ →* ℂ), IsChar θ → (IsCuspForm φ → IsCuspForm fun g => φ g * θ (GeneralLinearGroup.det g)) ∧
  ∀ u a e, Sat u φ a → IsUnramifiedWithValueAt θ u e → Sat u (fun g => φ g * θ (GeneralLinearGroup.det g)) (a.map (· * e))
def HeckeCharacterAlmostUnramified : Prop := ∀ (k : Type) [Field k] [NumberField k] (θ : (Ad k)ˣ →* ℂ), IsChar θ → (∀ᶠ u in cofinite, ∃ e, IsUnramifiedWithValueAt θ u e ∧ ‖e‖ = 1) ∧
  ∀ n, ∃ M, IsModulus₂ Set.univ M ∧ Lev Set.univ M fun g : G k n => θ (GeneralLinearGroup.det g)
def TwistPreservesRank : Prop := ∀ (k : Type) [Field k] [NumberField k] (f f' : Form k) θ, Twf f θ f' → f'.n = f.n
def TwistMapsClassToClass : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (pos : 0 < n) (φ₀ φ₁ : G k n → ℂ) (h₀ : IsCuspForm φ₀) (h₁ : IsCuspForm φ₁) (θ : (Ad k)ˣ →* ℂ) φ, IsChar θ → Twf ⟨n, pos, φ₀, h₀⟩ θ ⟨n, pos, φ₁, h₁⟩ →
  InCuspidalClass ⟨n, pos, φ₀, h₀⟩ φ → InCuspidalClass ⟨n, pos, φ₁, h₁⟩ fun g => φ g * θ (GeneralLinearGroup.det g)
def RationalZetaIntegralClassInvariance : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (f g : Form k) o, Same f g → HasRationalZetaIntegral v f o → HasRationalZetaIntegral v g o

def ExistsTwistedOrder : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) ϖ t (f : Form k) (ξ : CharactersOfLevelTrivialAt v ϖ t), IsUniformiserAndLevel v ϖ t → Eigen f → ∃ o, GivesTwistPoleOrders f ξ o
def TwistedOrderClassInvariance : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) ϖ t (f g : Form k) (ξ : CharactersOfLevelTrivialAt v ϖ t) o, Same f g → GivesTwistPoleOrders f ξ o → GivesTwistPoleOrders g ξ o

end GeneralLinearForms.IwahoriForms
