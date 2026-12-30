import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs

noncomputable section

namespace PadicSections
namespace G

open B

variable (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

def twOverSet (S : Set (HPlace k L)) (E : Type) [Field E] [Algebra L E]
    (W : ValuationSubring E) : Prop :=
  ∃ V ∈ S, W.comap (algebraMap L E) = V.1

def twUnramOff (S : Set (HPlace k L)) (E : IntermediateField L A) : Prop :=
  ∀ W : ValuationSubring E, W ≠ ⊤ → (∀ c : k, algebraMap L E (algebraMap k L c) ∈ W) →
    ¬ twOverSet k L S E W → galoisInertiaSet L E W = {1}

def twT (l : ℕ) (S : Set (HPlace k L)) : IntermediateField L A :=
  ⨆ E : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E}, E.1

abbrev towerGaloisGroup₂ (l : ℕ) (S : Set (HPlace k L)) : Type := twT k L A l S ≃ₐ[L] twT k L A l S

def towerPlace (l : ℕ) (S : Set (HPlace k L)) : Type :=
  {W : ValuationSubring (twT k L A l S) // W ≠ ⊤ ∧
    ∀ c : k, algebraMap L (twT k L A l S) (algebraMap k L c) ∈ W}

variable {k L A}

def twStab {l : ℕ} {S : Set (HPlace k L)} (W : towerPlace k L A l S) : Subgroup (towerGaloisGroup₂ k L A l S) where
  carrier := {σ | ∀ a, σ a ∈ W.1 ↔ a ∈ W.1}
  one_mem' := fun a => Iff.rfl
  mul_mem' := fun {σ τ} hσ hτ a => (hσ (τ a)).trans (hτ a)
  inv_mem' := fun {σ} hσ a => by
    have := hσ (σ⁻¹ a)
    rw [show σ (σ⁻¹ a) = a from AlgEquiv.apply_symm_apply σ a] at this
    exact this.symm

def towerInertiaGroupsOverSet (l : ℕ) (S : Set (HPlace k L)) : Set (Subgroup (towerGaloisGroup₂ k L A l S)) :=
  {I | ∃ W : towerPlace k L A l S, twOverSet k L S _ W.1 ∧ I = twStab W}

def twHypS (S : Set (HPlace k L)) : Prop :=
  S.Finite ∧ ∀ g : ℤ, IsGenus k L g → 0 < 2 * g - 2 + (S.ncard : ℤ)

def twFrob {l : ℕ} {S : Set (HPlace k L)} (Q : ℕ) (ph : twT k L A l S ≃+* twT k L A l S) : Prop :=
  (∃ d : ℕ, 1 ≤ d ∧ Q = ringChar k ^ d) ∧
  (∀ x : L, ∃ y : L, ph (algebraMap L _ x) = algebraMap L _ y) ∧
  (∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y) ∧
  (∀ c : k, ph (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c) ^ Q) ∧
  (∀ x : L, {y | ∃ m : ℕ, (⇑ph)^[m] (algebraMap L _ x) = y}.Finite) ∧
  ∀ W : ValuationSubring (twT k L A l S),
    (twOverSet k L S _ W ↔ twOverSet k L S _ (W.comap ph.toRingHom))

def twIsConj {l : ℕ} {S : Set (HPlace k L)} (ph : twT k L A l S ≃+* twT k L A l S)
    (g g' : towerGaloisGroup₂ k L A l S) : Prop :=
  ∀ x, g' x = ph (g (ph.symm x))

def twMatch {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}
    (S : Set (HPlace k L)) (S' : Set (HPlace k' L')) (Q : ℕ)
    (ph : twT k L A l S ≃+* twT k L A l S) (ps : twT k' L' A' l S' ≃+* twT k' L' A' l S')
    (al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S') : Prop :=
  IsAlgClosed k ∧ IsAlgClosed k' ∧ IsFunField k L ∧ IsFunField k' L' ∧
  IsAlgClosed A ∧ Algebra.IsAlgebraic L A ∧ IsAlgClosed A' ∧ Algebra.IsAlgebraic L' A' ∧
  (l : k) ≠ 0 ∧ (l : k') ≠ 0 ∧ l.Prime ∧
  twHypS S ∧ twHypS S' ∧ PadicSections.V.IsAlgebraicOverFiniteField k ∧ PadicSections.V.IsAlgebraicOverFiniteField k' ∧
  twFrob Q ph ∧ twFrob Q ps ∧
  (∀ I : Subgroup (towerGaloisGroup₂ k L A l S),
    I ∈ towerInertiaGroupsOverSet l S ↔ I.map al.toMulEquiv.toMonoidHom ∈ towerInertiaGroupsOverSet l S') ∧
  ∀ g g', twIsConj ph g g' → twIsConj ps (al g) (al g')

end G
end PadicSections

end
