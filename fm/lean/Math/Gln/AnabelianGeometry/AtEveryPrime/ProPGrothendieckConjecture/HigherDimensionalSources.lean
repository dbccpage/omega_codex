import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources


noncomputable section

namespace ProPGrothendieck.HigherDimensionalSources
open IntermediateField Polynomial

def HasVarietySourceAtEveryPrime {K k E : Type} [Field K] [Field k] [Algebra K k] [Group E] [TopologicalSpace E] (π : E →* (k ≃ₐ[K] k)) (R : Subgroup E) (n : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω) (L : IntermediateField K Ω) (_ : Algebra.IsAlgebraic L Ω) (A : Finset Ω)
    (e : algebraicClosure K Ω ≃ₐ[K] k) (φ : (Ω ≃ₐ[L] Ω) →* E), L = adjoin K (A : Set Ω) ∧ Algebra.trdeg K L = n ∧ Continuous φ ∧ φ.range = R ∧
    (∀ (s : Ω ≃ₐ[L] Ω) (x y : algebraicClosure K Ω), (y : Ω) = s x → e y = π (φ s) (e x)) ∧
    ∀ V : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ V) → (A : Set Ω) ⊆ V → ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ V, V.valuation (s x - x) < 1) → φ s = 1

end ProPGrothendieck.HigherDimensionalSources
