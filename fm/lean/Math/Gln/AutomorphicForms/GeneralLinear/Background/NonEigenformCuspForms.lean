import Gln.AutomorphicForms.GeneralLinear.Background.CofiniteProducts
import Gln.AutomorphicForms.GeneralLinear.Background.DiagonalCharacterForms
import Gln.AutomorphicForms.GeneralLinear.Background.SphericalAtRealPlace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.SatakeSystemBackground

def SatOn {k : Type} [Field k] [NumberField k] (T : Finset (Pl k)) (f : Form k) (a : Pl k → Multiset ℂ) : Prop := ∀ v ∈ T, Sat v f.φ (a v)
def LastEigR : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (f : Form F) (T : Finset (Pl F)) (a : Pl F → Multiset ℂ) (τ : F →+* ℂ) (l : Multiset ℂ), SatOn T f a → HasInfinitesimalCharacter τ f.φ l → FixedBySpecialOrthogonalAt τ f → ∃ g : Form F, g.n = f.n ∧ Eigen g ∧ SatOn T g a ∧ HasInfinitesimalCharacter τ g.φ l ∧ FixedBySpecialOrthogonalAt τ g
def ModuliOneOfInfinitesimalCharacter (P : Cls) (H : ℕ → Multiset ℂ → Prop) : Prop := TransferInputs → ∀ (F : Type) [Field F] [NumberField F], TotallyRealOrCM F → P F → ∀ (τ : F →+* ℂ) (f : Form F) (l : Multiset ℂ), HasInfinitesimalCharacter τ f.φ l → H f.n l → Ram f ∧ ∀ z ∈ l, ∃ m : ℤ, 2 * z.re = m
def LastSph0 : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (τ : F →+* ℂ) (f : Form F) (l : Multiset ℂ), FixedBySpecialOrthogonalAt τ f → HasInfinitesimalCharacter τ f.φ l → (∀ z ∈ l, |z.re| < 1 / 2) ∧ l.map (fun z => -(starRingEnd ℂ) z) = l

end GeneralLinearForms.SatakeSystemBackground
