import Gln.AutomorphicForms.GeneralLinear.Background.FieldClasses
import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.InducedParameters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.ProductsFromTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound

section
variable {k : Type} [Field k] [NumberField k]
def Aut (S : Finset (Pl k)) (γ : Sys k) : Prop := ∃ m, IsSum satakeSystemTheory S m ∧ ∀ v ∉ S, ev m v = γ v
def HasResidueDegreeOne (F : Type) [Field F] [NumberField F] [Algebra F k] (v : Pl k) : Prop := v.asIdeal.inertiaDeg (𝓞 F) = 1
def IsAutomorphicAtDegreeOnePlaces (F : Type) [Field F] [NumberField F] [Algebra F k] (S : Finset (Pl k)) (γ : Sys k) : Prop := ∃ m, IsSum satakeSystemTheory S m ∧ ∀ v ∉ S, HasResidueDegreeOne F v → ev m v = γ v
abbrev ShiftedCuspidalTerm (S : Finset (Pl k)) : Type := {x : ℝ × Sys k // IsSum satakeSystemTheory S {x}}
def fn (x : ℝ × Sys k) (p : PlaceExponentPair k) : ℂ := ps 1 (ev {x}) p
def tn (a b : Sys k) : Sys k := fun v => ten (a v) (b v)
def HasNonzeroEntriesOfCard (S : Finset (Pl k)) (n : ℕ) (c : Sys k) : Prop := ∀ v ∉ S, (c v).card = n ∧ (0 : ℂ) ∉ c v
end

def Tri (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] : Prop := ProductsExactOffLevelPlaces F ∧ StF F K ∧
  ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra F M), IsGalois F M ∧ StF F M ∧ Nonempty (K →ₐ[F] M) ∧ ∀ g : K →ₐ[F] M, @StF K M _ _ _ _ g.toRingHom.toAlgebra
def IsCyclotomicSquare (T : Set ℕ) (F K F' K' : Type) [Field F] [Field K] [Algebra F K] [Field F'] [Field K'] [Algebra F F'] [Algebra K K'] [Algebra F' K'] [Algebra F K'] : Prop :=
  IsScalarTower F F' K' ∧ IsScalarTower F K K' ∧ IsCyclotomicExtension T F F' ∧ IsCyclotomicExtension T K K'

def I_i1 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (S₀ : Finset (Pl F)) (S : Finset (Pl L)),
  ProductsExactOff S₀ → Over S₀ S → StAt S₀ S → LinearIndependent ℂ fun (x : ShiftedCuspidalTerm S) (u : {u : Pl L // u ∉ S ∧ HasResidueDegreeOne F u}) => fn x.1 (u.1, 1)
def I_sep : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (N : ℕ) (S : Finset (Pl K)) (c D : Sys K) (n n' : ℕ), Tri F K → OvN N S → HasNonzeroEntriesOfCard S n c → HasNonzeroEntriesOfCard S n' D →
  (∀ e : Pl K → ℂ, satakeSystemTheory.Cusp S (ch e) → IsAutomorphicAtDegreeOnePlaces F S (tn (res K (ind (k := F) K (tw c e))) D)) → IsAutomorphicAtDegreeOnePlaces F S (tn c D)
def PlaceSetsOverLevel : Prop := (∀ (k : Type) [Field k] [NumberField k] (N : ℕ), N ≠ 0 → 6 * discr k ∣ N → ∃ S : Finset (Pl k), OvN N S) ∧
  (∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (N : ℕ), 6 * discr K ∣ N → 6 * discr k ∣ N) ∧
  (∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (N : ℕ) (S : Finset (Pl k)) (S' : Finset (Pl K)), OvN N S → OvN N S' → Over S S') ∧
  (∀ (k : Type) [Field k] [NumberField k] (N N' : ℕ) (S S' : Finset (Pl k)), OvN N S → OvN N' S' → N ∣ N' → S ⊆ S') ∧
  ∀ (k : Type) [Field k] [NumberField k] (N : ℕ) (S : Finset (Pl k)), OvN N S → LevelPlaces S
def CyclotomicDegreeOnePlace : Prop := ∀ (F K F' K' : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [Field F'] [NumberField F'] [Field K'] [NumberField K'] [Algebra F F'] [Algebra K K'] [Algebra F' K'] [Algebra F K']
  (m N : ℕ) (S : Finset (Pl K)) (v : Pl K), IsCyclotomicSquare {m} F K F' K' → OvN N S → v ∉ S → m + 1 = Ideal.absNorm v.asIdeal →
  ∃ N' : ℕ, N ∣ N' ∧ N' ≠ 0 ∧ 6 * discr K' ∣ N' ∧ ∃ v' : Pl K', v'.under (𝓞 K) = v ∧ (N' : 𝓞 K') ∉ v'.asIdeal ∧ v'.asIdeal.inertiaDeg (𝓞 K) = 1 ∧ HasResidueDegreeOne F' v'
def I_M : Prop := ∀ (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L], ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra k M),
  IsGalois k M ∧ Nonempty (L →ₐ[k] M) ∧ (Module.finrank k L ≤ 4 → Group.IsSolvable Gal(M/k))
def I_sq : Prop := ∀ (d : ℕ) (T : Set ℕ) (k L L' : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra k L] [Algebra L L'] [Algebra k L'] [IsScalarTower k L L'],
  IsCyclotomicExtension T L L' → IsSolubleOrLowDegreeStep d k L → ∃ (k' : Type) (_ : Field k') (_ : NumberField k') (_ : Algebra k k') (_ : Algebra k' L'), IsCyclotomicSquare T k L k' L' ∧ IsSolubleOrLowDegreeStep d k' L'

end GeneralLinearForms.ProductsFromTransfers
