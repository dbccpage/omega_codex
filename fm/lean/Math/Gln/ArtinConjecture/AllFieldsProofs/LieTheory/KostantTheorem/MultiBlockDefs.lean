import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.Operators
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
namespace KosM
open KosA

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def rootVectorIndex {r a b : ℕ} (t : Fin r) (x : Fin a) (y : Fin b) : Fin (r * (a * b)) := finProdFinEquiv (t, finProdFinEquiv (x, y))

def blockKoszulDifferential {r a b : ℕ} (E : Fin r → Fin (a + b) → Fin (a + b) → Module.End ℂ V) (t : Fin r)
    (φ : Finset (Fin (r * (a * b))) → V) : Finset (Fin (r * (a * b))) → V :=
  ∑ x : Fin a, ∑ y : Fin b, eps (rootVectorIndex t x y) (pw (E t (Fin.castAdd b x) (Fin.natAdd a y)) φ)

def multiBlockKoszulDifferential {r a b : ℕ} (E : Fin r → Fin (a + b) → Fin (a + b) → Module.End ℂ V)
    (φ : Finset (Fin (r * (a * b))) → V) : Finset (Fin (r * (a * b))) → V :=
  ∑ t : Fin r, blockKoszulDifferential E t φ

def hKt {r a b : ℕ} (E : Fin r → Fin (a + b) → Fin (a + b) → Module.End ℂ V) (t : Fin r)
    (φ : Finset (Fin (r * (a * b))) → V) : Finset (Fin (r * (a * b))) → V :=
  ∑ x : Fin a, ∑ y : Fin b, iota (rootVectorIndex t x y) (pw (E t (Fin.natAdd a y) (Fin.castAdd b x)) φ)

def GxM {r a b : ℕ} (E : Fin r → Fin (a + b) → Fin (a + b) → Module.End ℂ V) (t : Fin r) (x x' : Fin a)
    (φ : Finset (Fin (r * (a * b))) → V) : Finset (Fin (r * (a * b))) → V :=
  fun S => E t (Fin.castAdd b x) (Fin.castAdd b x') (φ S) - ∑ y : Fin b, eps (rootVectorIndex t x' y) (iota (rootVectorIndex t x y) φ) S

def GyM {r a b : ℕ} (E : Fin r → Fin (a + b) → Fin (a + b) → Module.End ℂ V) (t : Fin r) (y y' : Fin b)
    (φ : Finset (Fin (r * (a * b))) → V) : Finset (Fin (r * (a * b))) → V :=
  fun S => E t (Fin.natAdd a y) (Fin.natAdd a y') (φ S) + ∑ x : Fin a, eps (rootVectorIndex t x y) (iota (rootVectorIndex t x y') φ) S

def leviCasimirBlock {r a b : ℕ} (E : Fin r → Fin (a + b) → Fin (a + b) → Module.End ℂ V) (t : Fin r)
    (φ : Finset (Fin (r * (a * b))) → V) : Finset (Fin (r * (a * b))) → V :=
  (∑ x : Fin a, ∑ x' : Fin a, GxM E t x x' (GxM E t x' x φ)) +
    (∑ y : Fin b, ∑ y' : Fin b, GyM E t y y' (GyM E t y' y φ)) +
    ∑ x : Fin a, ∑ y : Fin b, (GxM E t x x φ - GyM E t y y φ)

def homotopyLaplacianBlock {r a b : ℕ} (E : Fin r → Fin (a + b) → Fin (a + b) → Module.End ℂ V) (t : Fin r)
    (φ : Finset (Fin (r * (a * b))) → V) : Finset (Fin (r * (a * b))) → V :=
  (∑ x : Fin a, ∑ y : Fin b, pw (E t (Fin.natAdd a y) (Fin.castAdd b x) * E t (Fin.castAdd b x) (Fin.natAdd a y)) φ) +
    ∑ x : Fin a, ∑ y : Fin b, ∑ x' : Fin a, ∑ y' : Fin b,
      eps (rootVectorIndex t x y) (iota (rootVectorIndex t x' y')
        (pw (E t (Fin.castAdd b x) (Fin.natAdd a y) * E t (Fin.natAdd a y') (Fin.castAdd b x') -
          E t (Fin.natAdd a y') (Fin.castAdd b x') * E t (Fin.castAdd b x) (Fin.natAdd a y)) φ))

def BlocksCommute {r n : ℕ} (E : Fin r → Fin n → Fin n → Module.End ℂ V) : Prop :=
  ∀ t t', t ≠ t' → ∀ k l k' l', Commute (E t k l) (E t' k' l')

def IsJointIrreducibleHighestWeight {r n : ℕ} (E : Fin r → Fin n → Fin n → Module.End ℂ V) (lam : Fin r → Fin n → ℤ) : Prop :=
  (∃ v : V, v ≠ 0 ∧ (∀ t k, E t k k v = (lam t k : ℂ) • v) ∧ ∀ t k l, k < l → E t k l v = 0) ∧
  ∀ U : Submodule ℂ V, (∀ t k l, ∀ u ∈ U, E t k l u ∈ U) → U = ⊥ ∨ U = ⊤

end KosM

open KosA KosM in
def KostantHalfMultiBlock : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (r a b : ℕ)
    (E : Fin r → Fin (a + b) → Fin (a + b) → Module.End ℂ V) (lam μ : Fin r → Fin (a + b) → ℤ) (i : ℕ)
    (φ : Finset (Fin (r * (a * b))) → V),
    (∀ t, GlRel (E t)) → BlocksCommute E → IsJointIrreducibleHighestWeight E lam →
    (∀ S : Finset (Fin (r * (a * b))), S.card ≠ i → φ S = 0) → multiBlockKoszulDifferential E φ = 0 → (∀ ψ, multiBlockKoszulDifferential E ψ ≠ φ) →
    (∀ t x, GxM E t x x φ = (μ t (Fin.castAdd b x) : ℂ) • φ) → (∀ t y, GyM E t y y φ = (μ t (Fin.natAdd a y) : ℂ) • φ) →
    (∀ t x x', x < x' → GxM E t x x' φ = 0) → (∀ t y y', y < y' → GyM E t y y' φ = 0) →
    (∀ t, Multiset.map (rs (μ t)) Finset.univ.val = Multiset.map (rs (lam t)) Finset.univ.val) ∧
      i = ∑ t : Fin r, (Finset.univ.filter fun q : Fin a × Fin b =>
        rs (μ t) (Fin.castAdd b q.1) < rs (μ t) (Fin.natAdd a q.2)).card

end ArtinAllFieldsProofs.P3_11
