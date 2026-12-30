import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HyperbolicCurveGroup

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower
def AKs (p : ℕ) (P : Set ℕ) (K : Type) [Field K] (T : Cardinal → Prop → Prop → Prop) : Prop :=
  ∀ (Ω Q E : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (F : IntermediateField K Ω) [Algebra.IsAlgebraic F Ω] (A : Finset Ω) (R : Subalgebra K Ω)
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    (𝓘 : Set (Set Q)) (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)) (m : Ideal (integralClosure R Ω)) (k : IntermediateField K (algebraicClosure K Ω)),
    F = IntermediateField.adjoin K A → R = Algebra.adjoin K A → Continuous j → Function.Injective j → Continuous π → Function.Surjective π → π.ker = j.range →
    (∀ n : Ideal (integralClosure R Ω), n.IsMaximal → ∀ s : Ω ≃ₐ[F] Ω, (∀ y z : integralClosure R Ω, z.1 = s y → z - y ∈ n) → ∃ e, π e = s ∧ ∀ q, e * j q = j q * e) →
    (∀ e, ∀ x ∈ ⋃₀ 𝓘, e * j x * e⁻¹ ∈ j '' ⋃₀ 𝓘) → m.IsMaximal → FiniteDimensional K k →
    (IsHyperbolicCurveOuterAction p P 𝓘 fun (σ : algebraicClosure K Ω ≃ₐ[k] algebraicClosure K Ω) c =>
      ∃ e, (∀ y z : integralClosure R Ω, z.1 = π e y → (z ∈ m ↔ y ∈ m)) ∧ (∀ y, (σ y : Ω) = π e y) ∧ ∀ q, j (c q) = e * j q * e⁻¹) →
    T (Algebra.trdeg K F) (∃ x ∈ ⋃₀ 𝓘, x ≠ 1) (IsHyperbolicCurveArithmeticGroup p P 𝓘 j π)
def SubPadicHyperbolicFibreCriterion : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K : Type) [Field K], p ≠ 2 → p ∈ P → IsSubPadic p K → AKs p P K fun _ _ c => c
def SubPadicCuspExamples : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K : Type) [Field K] (d : ℕ), p ≠ 2 → p ∈ P → IsSubPadic p K → ¬ AKs p P K fun t u _ => t = d → ¬ u
end ProPGrothendieck.SurfaceActionLimitTower
