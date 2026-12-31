import Mathlib

set_option autoImplicit false

namespace ArtinAllFieldsProofs.Dim

structure Adm (V : Type) [PartialOrder V] where
  rel : V → V → Prop
  mono : ∀ x x' y' y : V, x ≤ x' → x' ≤ y' → y' ≤ y → rel x y → rel x' y'

def OrderedSimplex {V : Type} [PartialOrder V] (A : Adm V) (i : ℕ) : Type :=
  {c : Fin (i + 1) → V // StrictMono c ∧ A.rel (c 0) (c (Fin.last i))}

def face {V : Type} [PartialOrder V] (A : Adm V) {i : ℕ} (j : Fin (i + 2)) (c : OrderedSimplex A (i + 1)) :
    OrderedSimplex A i :=
  ⟨c.1 ∘ j.succAbove, c.2.1.comp (Fin.strictMono_succAbove j),
    A.mono _ _ _ _ (c.2.1.monotone (Fin.zero_le _))
      ((c.2.1.comp (Fin.strictMono_succAbove j)).monotone (Fin.zero_le _))
      (c.2.1.monotone (Fin.le_last _)) c.2.2⟩

noncomputable def bd {V : Type} [PartialOrder V] (A : Adm V) (i : ℕ) :
    (OrderedSimplex A (i + 1) →₀ ℤ) →ₗ[ℤ] (OrderedSimplex A i →₀ ℤ) :=
  Finsupp.linearCombination ℤ
    (fun c => ∑ j : Fin (i + 2), ((-1 : ℤ) ^ (j : ℕ)) • Finsupp.single (face A j c) (1 : ℤ))

noncomputable def aug {V : Type} [PartialOrder V] (A : Adm V) : (OrderedSimplex A 0 →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ (fun _ => (1 : ℤ))

open scoped Classical in
noncomputable def push {V : Type} [PartialOrder V] (A : Adm V) (φ : V → V) (i : ℕ) :
    (OrderedSimplex A i →₀ ℤ) →ₗ[ℤ] (OrderedSimplex A i →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun c =>
    if h : StrictMono (φ ∘ c.1) ∧ A.rel (φ (c.1 0)) (φ (c.1 (Fin.last i))) then
      Finsupp.single (⟨φ ∘ c.1, h⟩ : OrderedSimplex A i) (1 : ℤ)
    else 0)

def SuppIn {V : Type} [PartialOrder V] (A : Adm V) {i : ℕ} (U : Set V) (z : OrderedSimplex A i →₀ ℤ) :
    Prop :=
  ∀ c ∈ z.support, ∀ j, c.1 j ∈ U

def ChainFacesCompZero : Prop :=
  ∀ (V : Type) [PartialOrder V] (A : Adm V),
    (∀ i : ℕ, (bd A i).comp (bd A (i + 1)) = 0) ∧ (aug A).comp (bd A 0) = 0

def CsHomDown : Prop :=
  ∀ (V : Type) [PartialOrder V] (A : Adm V) (U : Set V) (φ : V → V), Monotone φ →
    (∀ x ∈ U, φ x ≤ x) →
    (∀ (i : ℕ) (c : OrderedSimplex A i), (∀ j, c.1 j ∈ U) → A.rel (φ (c.1 0)) (c.1 (Fin.last i))) →
    (∀ z : OrderedSimplex A 0 →₀ ℤ, SuppIn A U z → ∃ w, bd A 0 w = z - push A φ 0 z) ∧
    ∀ (i : ℕ) (z : OrderedSimplex A (i + 1) →₀ ℤ), SuppIn A U z → bd A i z = 0 →
      ∃ w, bd A (i + 1) w = z - push A φ (i + 1) z

def CsHomUp : Prop :=
  ∀ (V : Type) [PartialOrder V] (A : Adm V) (U : Set V) (φ : V → V), Monotone φ →
    (∀ x ∈ U, x ≤ φ x) →
    (∀ (i : ℕ) (c : OrderedSimplex A i), (∀ j, c.1 j ∈ U) → A.rel (c.1 0) (φ (c.1 (Fin.last i)))) →
    (∀ z : OrderedSimplex A 0 →₀ ℤ, SuppIn A U z → ∃ w, bd A 0 w = z - push A φ 0 z) ∧
    ∀ (i : ℕ) (z : OrderedSimplex A (i + 1) →₀ ℤ), SuppIn A U z → bd A i z = 0 →
      ∃ w, bd A (i + 1) w = z - push A φ (i + 1) z

end ArtinAllFieldsProofs.Dim
