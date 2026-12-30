import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped ComplexConjugate

noncomputable section
namespace GeneralLinearForms.SatakeSystemBackground

section
variable (k : Type) [Field k] [NumberField k]

def JacquetShalikaSatakeUnitarity : Prop := ∀ (f : Form k) (v : Pl k) (a : Multiset ℂ), Sat v f.φ a →
  a.map (fun z => (conj z)⁻¹) = a ∧ ∀ z ∈ a, ‖z‖ ^ 2 < q v

def RankinSelbergContinuation : Prop := ∀ (f g : Form k) (S : Finset (Pl k)) (a b : Pl k → Multiset ℂ), Par f S a → Par g S b →
  ∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s | 0 < s.re} ∧ (∀ s : ℂ, 1 ≤ s.re → H s ≠ 0) ∧
    ((∃ u : ℝ, (∀ v ∉ S, b v = (a v).map (· * qs v (u * I))) ∧
      IsEuler S (fun v => eulerFactorPolynomial (ten (a v) ((b v).map (·⁻¹)))) fun s => H s / (s - 1 - u * I)) ∨
    ((¬ ∃ u : ℝ, ∀ v ∉ S, b v = (a v).map (· * qs v (u * I))) ∧
      IsEuler S (fun v => eulerFactorPolynomial (ten (a v) ((b v).map (·⁻¹)))) H))

variable {k} {k' : Type} [Field k'] [NumberField k'] [Algebra k k']

def ParUp (f : Form k') (S : Finset (Pl k)) (A : Pl k' → Multiset ℂ) : Prop :=
  ∀ w : Pl k', w.under (𝓞 k) ∉ S → Sat w f.φ (A w)
def AsaiAt (ε : ℂ) (A : Pl k' → Multiset ℂ) (l : ℂ) (v : Pl k) (E : ℂ → ℂ) : Prop :=
  (∀ w w' : Pl k', w ≠ w' → w.under (𝓞 k) = v → w'.under (𝓞 k) = v → ∀ X, E X = eulerFactorPolynomial (ten (A w) (A w')) (l * X)) ∧
  ∀ w : Pl k', w.under (𝓞 k) = v → w.asIdeal.inertiaDeg (𝓞 k) = 2 →
    ∀ X, E X = eulerFactorPolynomial (A w) (ε * l * X) * eulerFactorPolynomial (((A w).powersetCard 2).map Multiset.prod) ((l * X) ^ 2)

variable (k k')

end

end GeneralLinearForms.SatakeSystemBackground
