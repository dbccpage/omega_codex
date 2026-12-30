import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
namespace KosA

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def GlRel {n : ℕ} (E : Fin n → Fin n → Module.End ℂ V) : Prop :=
  ∀ k l m p, E k l * E m p - E m p * E k l = (if l = m then E k p else 0) - (if p = k then E m l else 0)

def IsIrreducibleHighestWeight {n : ℕ} (E : Fin n → Fin n → Module.End ℂ V) (lam : Fin n → ℤ) : Prop :=
  (∃ v : V, v ≠ 0 ∧ (∀ k, E k k v = (lam k : ℂ) • v) ∧ ∀ k l, k < l → E k l v = 0) ∧
  ∀ U : Submodule ℂ V, (∀ k l, ∀ u ∈ U, E k l u ∈ U) → U = ⊥ ∨ U = ⊤

def sgn {d : ℕ} (j : Fin d) (S : Finset (Fin d)) : ℤ := (-1) ^ (S.filter (· < j)).card

def ix {a b : ℕ} (x : Fin a) (y : Fin b) : Fin (a * b) := finProdFinEquiv (x, y)

def eps {d : ℕ} (j : Fin d) (φ : Finset (Fin d) → V) : Finset (Fin d) → V :=
  fun S => if j ∈ S then sgn j S • φ (S.erase j) else 0

def iota {d : ℕ} (j : Fin d) (φ : Finset (Fin d) → V) : Finset (Fin d) → V :=
  fun S => if j ∈ S then 0 else sgn j (insert j S) • φ (insert j S)

def dK {a b : ℕ} (E : Fin (a + b) → Fin (a + b) → Module.End ℂ V) :
    Module.End ℂ (Finset (Fin (a * b)) → V) :=
  LinearMap.pi fun S => ∑ j ∈ S, sgn j S •
    (E (Fin.castAdd b (finProdFinEquiv.symm j).1) (Fin.natAdd a (finProdFinEquiv.symm j).2) ∘ₗ
      LinearMap.proj (S.erase j))

def FirstLeviOperator {a b : ℕ} (E : Fin (a + b) → Fin (a + b) → Module.End ℂ V) (x x' : Fin a)
    (φ : Finset (Fin (a * b)) → V) : Finset (Fin (a * b)) → V :=
  fun S => E (Fin.castAdd b x) (Fin.castAdd b x') (φ S) - ∑ y : Fin b, eps (ix x' y) (iota (ix x y) φ) S

def SecondLeviOperator {a b : ℕ} (E : Fin (a + b) → Fin (a + b) → Module.End ℂ V) (y y' : Fin b)
    (φ : Finset (Fin (a * b)) → V) : Finset (Fin (a * b)) → V :=
  fun S => E (Fin.natAdd a y) (Fin.natAdd a y') (φ S) + ∑ x : Fin a, eps (ix x y) (iota (ix x y') φ) S

def rs {n : ℕ} (μ : Fin n → ℤ) (k : Fin n) : ℤ := μ k + ((n - 1 - (k : ℕ) : ℕ) : ℤ)

end KosA

open KosA in
def KostantSingleBlock : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (a b : ℕ)
    (E : Fin (a + b) → Fin (a + b) → Module.End ℂ V) (lam μ : Fin (a + b) → ℤ) (i : ℕ)
    (φ : Finset (Fin (a * b)) → V),
    GlRel E → IsIrreducibleHighestWeight E lam →
    (∀ S : Finset (Fin (a * b)), S.card ≠ i → φ S = 0) → dK E φ = 0 → (∀ ψ, dK E ψ ≠ φ) →
    (∀ x, FirstLeviOperator E x x φ = (μ (Fin.castAdd b x) : ℂ) • φ) → (∀ y, SecondLeviOperator E y y φ = (μ (Fin.natAdd a y) : ℂ) • φ) →
    (∀ x x', x < x' → FirstLeviOperator E x x' φ = 0) → (∀ y y', y < y' → SecondLeviOperator E y y' φ = 0) →
    Multiset.map (rs μ) Finset.univ.val = Multiset.map (rs lam) Finset.univ.val ∧
      i = (Finset.univ.filter fun q : Fin a × Fin b =>
        rs μ (Fin.castAdd b q.1) < rs μ (Fin.natAdd a q.2)).card

end ArtinAllFieldsProofs.P3_11
