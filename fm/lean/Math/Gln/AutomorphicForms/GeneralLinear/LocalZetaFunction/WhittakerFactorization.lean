import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.LocalFunctionalEquation
import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.TwoSidesDefs
import Gln.AutomorphicForms.GeneralLinear.ClassAdmissibility.ConvolutionEigenspaces

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology BoundedContinuousFunction

noncomputable section
namespace GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ForcedZeros GeneralLinearForms.GammaMultiplicativity

def IsCutOffOperatorAtPlace {k : Type} [Field k] [NumberField k] (v : Pl k) (n : ℕ) (M₀ : (Ad k)ˣ) (μ : G k n →₀ ℂ) (M : (Ad k)ˣ) (U : Set (G k n)) : Prop := IsModulus₂ {v} M ∧ (∀ y ∈ μ.support, IsTrivialOffPlaces {v} y ∧ Uni y) ∧ (∀ η ∈ U, Near {v} 0 M₀ η) ∧
  (∀ η, Near {v} 0 M η → IsUnipotentFromRow (n - 1) η → ∃ b, ∃ η' ∈ U, IsUnipotentFromRow 0 b ∧ Near {v} 0 M₀ b ∧ η = b * η') ∧ ∀ Λ : G k n → ℂ, Lev {v} M₀ Λ → Lev {v} M (act μ Λ) ∧
   ∀ g x, IsTrivialOffPlaces {v} g → IsUnipotentFromRow (n - 1) g → Ofs {v} x → IsPartialWhittakerType 1 {v} 0 Λ →
    (∀ b, ∀ η ∈ U, IsUnipotentFromRow 0 b → g = b * η → act μ Λ (g * x) = Λ (b * x)) ∧ ((∀ b, ∀ η ∈ U, IsUnipotentFromRow 0 b → g ≠ b * η) → act μ Λ (g * x) = 0)

def St_irr : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) φ M, InCuspidalClass f φ → ‖pv v M.val‖ ≤ 1 → IsSimpleVector v M φ → ∀ ψ ∈ spn {v} φ, ψ ≠ 0 → φ ∈ spn {v} ψ
def SchurOnSpan : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) φ M, InCuspidalClass f φ → ‖pv v M.val‖ ≤ 1 → IsSimpleVector v M φ → ∀ a ∈ spn {v} φ, ∀ b ∈ spn {v} φ, ∀ y, gv v y = 1 → TranslatedInnerProduct a b y * TranslatedInnerProduct φ φ 1 = TranslatedInnerProduct a b 1 * TranslatedInnerProduct φ φ y
def WhittakerProportionalOffPlace : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) ψ ψ' (M₀ M : (Ad k)ˣ) μ U, InCuspidalClass f ψ → InCuspidalClass f ψ' → Lev {v} M₀ ψ → Lev {v} M₀ ψ' → IsCutOffOperatorAtPlace v f.n M₀ μ M U → (∃ y, gv v y = 1 ∧ co 1 0 ψ y ≠ 0) → (∃ y, gv v y = 1 ∧ co 1 0 ψ' y ≠ 0) →
  (∀ x, gv v x = 1 → TranslatedInnerProduct (act μ ψ) ψ' x = 0) → ∃ (d : GivenVectorRankinSelbergData k f.n f.n) (η' : (Ad k)ˣ →* ℂ) (φ' : AdelicBoundedContinuous k f.n) (C₀ : GL (Fin f.n) (d.v.adicCompletion k) → ℂ), d.Ok ∧ d.IsSecondCuspidalVector η' (cj d.A) φ' ∧
  d.IntegrandFactorsAtPlace (co (-1) 0 φ') C₀ ∧ LocalMeanTorusSeriesCondition d.v 0 C₀ (fun _ => 1) ∧ satakeSystemTheory.Cusp d.PlacesWithChosenPlace d.A ∧ ∀ w ∈ d.V, ∀ y, IsTrivialOffPlaces d.S y → per 0 (fun g => w (g * y) * φ' g) = 0
def St_one : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) φ M₁ ψ ψ' (M₀ M : (Ad k)ˣ) μ U, InCuspidalClass f φ → ‖pv v M₁.val‖ ≤ 1 → IsSimpleVector v M₁ φ → ψ ∈ spn {v} φ → ψ' ∈ spn {v} φ → Lev {v} M₀ ψ → Lev {v} M₀ ψ' → IsCutOffOperatorAtPlace v f.n M₀ μ M U →
  (∃ y, gv v y = 1 ∧ co 1 0 ψ y ≠ 0) → (∃ y, gv v y = 1 ∧ co 1 0 ψ' y ≠ 0) → TranslatedInnerProduct (act μ ψ) ψ' 1 ≠ 0
def WhittakerFactorsAtPlace : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) φ M, InCuspidalClass f φ → ‖pv v M.val‖ ≤ 1 → IsSimpleVector v M φ → ∃ w κ, WhittakerFactorsAtPlace₂ v 1 φ w κ
def FactorizationUnderCharacterScaling : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (n : ℕ) (c : k) (φ : G k n → ℂ) w κ, c ≠ 0 → Continuous φ → IsInvariantRationalUnipotentFromRow n φ → WhittakerFactorsAtPlace₂ v 1 φ w κ → ∃ w' κ', WhittakerFactorsAtPlace₂ v c φ w' κ'

end GeneralLinearForms.LocalZetaFunction
