import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafTheoremInstance.GaloisHypotheses

namespace AbsoluteGrothendieck.PadicGaloisTowers.Gal

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

def embeddingInducedByInertia (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (E : IntermediateField (completedMaxUnramified p) ℂ_[p]), (∀ y : E, IsIntegral (completedMaxUnramified p) y) →
    ∀ φ : E →ₐ[completedMaxUnramified p] ℂ_[p], ∃ σ : padicInertiaSubgroup p, ∀ y : E, σ • (y : ℂ_[p]) = φ y

def galoisAutInducedByInertia (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (L : IntermediateField (completedMaxUnramified p) ℂ_[p]), FiniteDimensional (completedMaxUnramified p) L →
    IsGalois (completedMaxUnramified p) L →
    ∀ e : L ≃ₐ[completedMaxUnramified p] L, ∃ σ : padicInertiaSubgroup p, ∀ y : L, σ • (y : ℂ_[p]) = (e y : ℂ_[p])

def relEmbeddingInducedByInertia (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (F E : IntermediateField (completedMaxUnramified p) ℂ_[p]), F ≤ E → FiniteDimensional (completedMaxUnramified p) E →
    ∀ φ : E →ₐ[completedMaxUnramified p] ℂ_[p], (∀ y : E, (y : ℂ_[p]) ∈ F → φ y = y) →
      ∃ σ : padicInertiaSubgroup p, (∀ x ∈ F, σ • x = x) ∧ ∀ y : E, σ • (y : ℂ_[p]) = φ y

def relAutInducedByInertia (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (F E : IntermediateField (completedMaxUnramified p) ℂ_[p]), F ≤ E → FiniteDimensional (completedMaxUnramified p) E →
    ∀ e : E ≃ₐ[completedMaxUnramified p] E, (∀ y : E, (y : ℂ_[p]) ∈ F → (e y : ℂ_[p]) = y) →
      ∃ σ : padicInertiaSubgroup p, (∀ x ∈ F, σ • x = x) ∧ ∀ y : E, σ • (y : ℂ_[p]) = (e y : ℂ_[p])

def conjugateInducedByInertia (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (F : IntermediateField (completedMaxUnramified p) ℂ_[p]), FiniteDimensional (completedMaxUnramified p) F →
    ∀ t y : ℂ_[p], IsIntegral F t → Polynomial.aeval y (minpoly F t) = 0 →
      ∃ σ : padicInertiaSubgroup p, (∀ x ∈ F, σ • x = x) ∧ σ • t = y

end AbsoluteGrothendieck.PadicGaloisTowers.Gal
