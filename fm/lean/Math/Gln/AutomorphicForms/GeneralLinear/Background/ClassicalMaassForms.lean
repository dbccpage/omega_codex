import Gln.AutomorphicForms.GeneralLinear.Background.CofiniteProducts
import Gln.AutomorphicForms.GeneralLinear.Background.DiagonalCharacterForms
import Gln.AutomorphicForms.GeneralLinear.Background.SphericalAtRealPlace

open NumberField Complex RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate Classical MatrixGroups

noncomputable section
namespace GeneralLinearForms.ClassicalForms
open GeneralLinearForms.SatakeSystemBackground

def LastCl : Prop := ∀ (n N : ℕ) l (φ : GL (Fin n) ℝ → ℂ), MaassFn N l φ → l.sum = 0 ∧ ∃ (f : Form ℚ) (S : Finset (Pl ℚ)) (a : Pl ℚ → Multiset ℂ),
  f.n = n ∧ (∀ v, v ∈ S ↔ (N : 𝓞 ℚ) ∈ v.asIdeal) ∧ Par f S a ∧ ∀ τ, FixedBySpecialOrthogonalAt τ f ∧ HasInfinitesimalCharacter τ f.φ l
def ClOf (P : Prop) (Q : ℕ → Multiset ℂ → Prop) : Prop := P → ∀ (n N : ℕ) l (φ : GL (Fin n) ℝ → ℂ), MaassFn N l φ → Q n l
def ImpliesPurelyImaginary (H : ℕ → Multiset ℂ → Prop) (n : ℕ) (l : Multiset ℂ) : Prop := H n l → ∀ z ∈ l, z.re = 0
def MaassJacquetShalikaBound : Prop := ClOf True fun _ l => (∀ z ∈ l, |z.re| < 1 / 2) ∧ l.map (fun z => -conj z) = l

end GeneralLinearForms.ClassicalForms
