import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.LocalCharactersTwists
import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.TwistedSeriesOrders

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.IwahoriForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries

def PrincipalSeriesClassInvariance : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) ϖ t (f g : Form k) (L : List (CharactersOfLevelTrivialAt v ϖ t × ℂ)), Same f g → HasFullPrincipalSeriesRelations g L → HasFullPrincipalSeriesRelations f L

def ConjugateOfInducedFunction : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) ϖ t (n : ℕ) (L : List (CharactersOfLevelTrivialAt v ϖ t × ℂ)) (F : GL (Fin n) (v.adicCompletion k) → ℂ), IsUniformiserAndLevel v ϖ t → Ind (chL L) F →
  Ind (chL (L.map fun x => (x.1⁻¹, conj x.2))) fun g => conj (F g)
def ConjugationMapsClassToClass : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (pos : 0 < n) (φ₀ φ₁ : G k n → ℂ) (h₀ : IsCuspForm φ₀) (h₁ : IsCuspForm φ₁) φ, (∀ᶠ u in cofinite, ∃ a, Sat u φ₀ a ∧ Sat u φ₁ (a.map fun z => conj z)) →
  InCuspidalClass ⟨n, pos, φ₀, h₀⟩ φ → InCuspidalClass ⟨n, pos, φ₁, h₁⟩ fun g => conj (φ g)

def DualOfInducedFunction : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) ϖ t (n : ℕ) (L : List (CharactersOfLevelTrivialAt v ϖ t × ℂ)) (F : GL (Fin n) (v.adicCompletion k) → ℂ), IsUniformiserAndLevel v ϖ t → L.length = n → Ind (chL L) F →
  Ind (chL (L.reverse.map fun x => x⁻¹)) fun g => F (wl n * transposeInverse₃ g * wl n)
def DualMapsClassToClass : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (pos : 0 < n) (φ₀ φ₁ : G k n → ℂ) (h₀ : IsCuspForm φ₀) (h₁ : IsCuspForm φ₁) φ, (∀ᶠ u in cofinite, ∃ a, Sat u φ₀ a ∧ Sat u φ₁ (a.map fun z => z⁻¹)) →
  InCuspidalClass ⟨n, pos, φ₀, h₀⟩ φ → InCuspidalClass ⟨n, pos, φ₁, h₁⟩ (dl φ)
def St_Xdl : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] (v : Pl k) ϖ t (f g : Form k) (L : List (CharactersOfLevelTrivialAt v ϖ t × ℂ)), IsUniformiserAndLevel v ϖ t → HasFullPrincipalSeriesRelations f L →
  (∀ᶠ u in cofinite, ∃ a, Sat u f.φ a ∧ Sat u g.φ (a.map fun z => z⁻¹)) → HasFullPrincipalSeriesRelations g (L.reverse.map fun x => x⁻¹)

end GeneralLinearForms.IwahoriForms
