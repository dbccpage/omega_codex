import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.Defs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.ProductsFromTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound

def St_a0 : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (γ : Sys k), Aut S γ ↔ ∃ Y : RealIsobaricSum k, ∀ v ∉ S, Y.HasIsobaricSatakeParameters v (γ v)
def AutomorphicSumClosureProperties : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)), (∀ S' γ, S ⊆ S' → Aut S γ → Aut S' γ) ∧ (∀ γ γ', Aut S γ → Aut S γ' → Aut S (γ + γ')) ∧
  (∀ a, satakeSystemTheory.Cusp S a → Aut S a) ∧ (∀ γ γ', EqOff S γ γ' → Aut S γ → Aut S γ') ∧ ∀ m, IsSum satakeSystemTheory S m → Aut S (ev m)
def St_a1 : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (m : Multiset (ℝ × Sys k)), IsSum satakeSystemTheory S m → ∃ n, m.card ≤ n ∧ HasNonzeroEntriesOfCard S n (ev m)
def St_aT : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (e : Pl k → ℂ), satakeSystemTheory.Cusp S (ch e) → (∀ v ∉ S, e v ≠ 0) ∧ (∀ γ, Aut S γ → Aut S (tw γ e)) ∧
  ∃ T : Equiv.Perm (ShiftedCuspidalTerm S), ∀ x, (T x).1.1 = x.1.1 ∧ EqOff S (T x).1.2 (tw x.1.2 e) ∧ ∀ p : PlaceExponentPair k, p.1 ∉ S → fn (T x).1 p = e p.1 ^ (p.2 : ℕ) * fn x.1 p
def LiftsOfSumsAreSums : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (S : Finset (Pl k)) (S' : Finset (Pl K)) (γ : Sys k), StAt S S' → Over S S' → Aut S γ → Aut S' (res K γ)
def InductionsOfSumsAreSums : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (S : Finset (Pl k)) (S' : Finset (Pl K)) (γ : Sys K), StAt S S' → Over S S' → Aut S' γ → Aut S (ind K γ)
def ProductsOfSumsAreSums : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (γ γ' : Sys k), ProductsExactOff S → Aut S γ → Aut S γ' → Aut S (tn γ γ')
def St_aC : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (S : Finset (Pl k)) (S' : Finset (Pl K)) (e : Pl k → ℂ), StAt S S' → Over S S' → satakeSystemTheory.Cusp S (ch e) → satakeSystemTheory.Cusp S' (ch (characterBaseChange K e))
def SumsEqualOfIndependentTraces : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (A : Pl k → Prop) (m m' : Multiset (ℝ × Sys k)), (LinearIndependent ℂ fun (x : ShiftedCuspidalTerm S) (u : {u : Pl k // A u}) => fn x.1 (u.1, 1)) →
  IsSum satakeSystemTheory S m → IsSum satakeSystemTheory S m' → (∀ u, A u → ev m u = ev m' u) → m = m'
def SystemLiftsInTowers : Prop := ∀ (k K L : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Field L] [NumberField L] [Algebra k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (a : Sys k), res L (res K a) = res L a
def SystemInductionsInTowers : Prop := ∀ (k K L : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Field L] [NumberField L] [Algebra k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (b : Sys L), ind (k := k) K (ind (k := K) L b) = ind (k := k) L b
def IteratedNthRoots : Prop := ∀ (f f' : ℕ) (z : ℂ), 0 < f → 0 < f' → (Polynomial.nthRoots f' z).bind (Polynomial.nthRoots f) = Polynomial.nthRoots (f * f') z
def St_tr : Prop := ∀ (k K L : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Field L] [NumberField L] [Algebra k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L], StF k K → StF K L → StF k L

end GeneralLinearForms.ProductsFromTransfers
