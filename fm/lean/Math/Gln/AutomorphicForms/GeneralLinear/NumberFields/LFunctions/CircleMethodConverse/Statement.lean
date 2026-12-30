import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Steps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

noncomputable section
namespace GeneralLinearForms.Arcs
open NumberField Filter
open GeneralLinearForms.WhittakerRays (HasRationalZetaIntegral)
variable {E : Type} [Field E] [NumberField E] [GeneralLinearForms.RankinSelbergDefinitions.AdeleTopologyProperties E]

def HasRoots (f : RamanujanSelberg.Form E) (β : RamanujanSelberg.Pl E → Multiset ℂ) : Prop :=
  ∀ v, 0 ∉ β v ∧ ∃ o, HasRationalZetaIntegral v f o ∧ ∀ z ≠ 0, (β v).count z = (o z).toNat

variable (E)
def St_local : Prop := ∀ (r : ℕ) (pos : 0 < r) α (φ : RamanujanSelberg.G E r → ℂ), InClass α φ → φ ≠ 0 → ∃ (h : RamanujanSelberg.IsCuspForm φ) (β : _),
  (∀ᶠ v in cofinite, ∃ b, RamanujanSelberg.Sat v φ b) ∧ HasRoots ⟨r, pos, φ, h⟩ β ∧ ∀ v, ∃ g, IsLocal v α (β v) g

def St_converse : Prop := ∀ (a : ℕ → RamanujanSelberg.Pl E → ℂ) (n : ℕ) (θ : ℝ), Bdd a → 1 ≤ n → 1 ≤ θ → n * θ < n + 1 →
  (∃ v, RamanujanBound.Change.SelfDual (RamanujanBound.Change.localAdditiveCharacter₂ 1 v) ∧ ∀ i < n, a i v ≠ 0) →
  ¬∀ᶠ k in atTop, ∃ C, ∀ (f : RamanujanSelberg.Form E) β, f.n ≤ n → (∀ᶠ v in cofinite, ∃ b, RamanujanSelberg.Sat v f.φ b) → HasRoots f β → Growth a n θ k C β

end GeneralLinearForms.Arcs
