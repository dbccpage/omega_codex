import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerRigidity.Statement

noncomputable section

namespace PadicSections.G

open B

def GenRigLayer {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (l : ℕ) (S : Set (HPlace k L)) (N : IntermediateField L A) : Prop :=
  N ≤ twT k L A l S ∧ FiniteDimensional L N ∧ IsGalois L N

def GenRigGood (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (N : IntermediateField L A) : Prop :=
  letI : Algebra k N := ((algebraMap L N).comp (algebraMap k L)).toAlgebra
  ∃ g : ℤ, 2 ≤ g ∧ IsGenus k N g

def RigidityAutPreservesLayers : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    IsAlgClosed k → IsAlgClosed A → Algebra.IsAlgebraic L A → B.IsFunField k L →
  ∀ (p l : ℕ), p.Prime → CharP k p → l.Prime → l ≠ p → UltralimitFunctionField.PicAll →
  ∀ (S : Set (HPlace k L)), twHypS (k := k) (L := L) S →
  ∀ σ : twT k L A l S ≃+* twT k L A l S,
    (∀ c : k, σ (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c)) →
    (∀ x : L, ∃ y : L, σ (algebraMap L _ x) = algebraMap L _ y) →
    (∀ x : L, ∃ y : L, σ.symm (algebraMap L _ x) = algebraMap L _ y) →
    (∀ (δ : towerGaloisGroup₂ k L A l S) (a : twT k L A l S), σ (δ a) = δ (σ a)) →
  ∀ N : IntermediateField L A, GenRigLayer l S N →
    ∀ a : twT k L A l S, ((a : A) ∈ N ↔ ((σ a : twT k L A l S) : A) ∈ N)

def HigherGenusLayersExhaustTower : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    IsAlgClosed k → IsAlgClosed A → Algebra.IsAlgebraic L A → B.IsFunField k L →
  ∀ (p l : ℕ), p.Prime → CharP k p → l.Prime → l ≠ p → UltralimitFunctionField.PicAll →
  ∀ (S : Set (HPlace k L)), twHypS (k := k) (L := L) S →
  ∀ σ : twT k L A l S ≃+* twT k L A l S,
    (∀ c : k, σ (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c)) →
    (∀ x : L, ∃ y : L, σ (algebraMap L _ x) = algebraMap L _ y) →
    (∀ x : L, ∃ y : L, σ.symm (algebraMap L _ x) = algebraMap L _ y) →
    (∀ (δ : towerGaloisGroup₂ k L A l S) (a : twT k L A l S), σ (δ a) = δ (σ a)) →
  ∀ a : twT k L A l S, ∃ N : IntermediateField L A,
    GenRigLayer l S N ∧ GenRigGood k L A N ∧ (a : A) ∈ N

def RigidityOnHigherGenusLayer : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    IsAlgClosed k → IsAlgClosed A → Algebra.IsAlgebraic L A → B.IsFunField k L →
  ∀ (p l : ℕ), p.Prime → CharP k p → l.Prime → l ≠ p → UltralimitFunctionField.PicAll →
  ∀ (S : Set (HPlace k L)), twHypS (k := k) (L := L) S →
  ∀ σ : twT k L A l S ≃+* twT k L A l S,
    (∀ c : k, σ (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c)) →
    (∀ x : L, ∃ y : L, σ (algebraMap L _ x) = algebraMap L _ y) →
    (∀ x : L, ∃ y : L, σ.symm (algebraMap L _ x) = algebraMap L _ y) →
    (∀ (δ : towerGaloisGroup₂ k L A l S) (a : twT k L A l S), σ (δ a) = δ (σ a)) →
  ∀ N : IntermediateField L A, GenRigLayer l S N → GenRigGood k L A N →
    (∀ a : twT k L A l S, ((a : A) ∈ N ↔ ((σ a : twT k L A l S) : A) ∈ N)) →
    ∀ a : twT k L A l S, (a : A) ∈ N → σ a = a

structure GenRigSteps : Prop where
  keep : RigidityAutPreservesLayers
  cof : HigherGenusLayersExhaustTower
  layer : RigidityOnHigherGenusLayer

theorem genRig_of_steps (h : GenRigSteps) : TowerCentraliserRigidity := by
  intro k L A _ _ _ _ _ hk hA halg hF p l hp hc hl hlp hPic S hS σ h1 h2 h3 h4 a
  obtain ⟨N, hN, hg, ha⟩ := h.cof k L A hk hA halg hF p l hp hc hl hlp hPic S hS σ h1 h2 h3 h4 a
  exact h.layer k L A hk hA halg hF p l hp hc hl hlp hPic S hS σ h1 h2 h3 h4 N hN hg
    (h.keep k L A hk hA halg hF p l hp hc hl hlp hPic S hS σ h1 h2 h3 h4 N hN) a ha

end PadicSections.G
