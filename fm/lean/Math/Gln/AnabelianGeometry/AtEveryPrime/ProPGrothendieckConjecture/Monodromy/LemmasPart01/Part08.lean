import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart01.Part08


noncomputable section

namespace ProPGrothendieck.MonodromyTensorLemmas.A
open Filter Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.L0 (Qb)

def NormToRationalsAtEveryPrime : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω Γ : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group Γ] [TopologicalSpace Γ] [Pf Γ] (π : Γ →* Ω ≃ₐ[K] Ω), 2 ≤ p → Continuous π → IsOpen (π.range : Set (Ω ≃ₐ[K] Ω)) →
  ∃ (d : ℕ) (t : Fin d → Γ) (c : ℤ_[p]ˣ), ¬ IsOfFinOrder c ∧ ∀ (w : ℤ) (θ : Γ →* ℂ_[p]) (L : IntermediateField ℚ_[p] (Qb p)), Continuous θ → FiniteDimensional ℚ_[p] L → (∀ᶠ e in 𝓝 1, ∃ x ∈ L, θ e = x) → (∀ ι, ∃ m, HasWeightAtEmbedding π θ ι m) → IsPureAtConjugates π θ w →
    IsOfFinOrder ((∏ i, θ (t i)) ^ 2 * zC p (c ^ (-w) : ℤ_[p]ˣ))

end ProPGrothendieck.MonodromyTensorLemmas.A
