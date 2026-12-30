import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.InertiaGeneratedAtPoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.DecompositionAtInfinity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.CanonicalGenerator

namespace AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
noncomputable section

theorem ge_dec : Dec_Cut := decomposition_surjective_at_rational_point

theorem canonical_generator_generates_inertia : Pui_Cut := inertia_generated_at_finite_point

theorem ge_gen : ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
    [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] (O : ValuationSubring Ω) (a : Ω) (M : ℕ+) (ζ : Ω),
    IsPlaceOverPoint K O a → IsPrimitiveRoot ζ (M : ℕ) → ∃ ν : Ω ≃ₐ[RatFunc K] Ω, Ine K O ν ∧
      ∀ r : Ω, r ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - a → ν r = ζ * r := exists_inertia_root_X_sub_eq_mul

theorem inertia_moves_roots_X_inv_at_infinity : ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
    [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] (O : ValuationSubring Ω) (M : ℕ+) (ζ : Ω),
    ((∀ c : K, algebraMap K Ω c ∈ O) ∧ algebraMap (RatFunc K) Ω RatFunc.X ∉ O) → IsPrimitiveRoot ζ (M : ℕ) →
    ∃ ν : Ω ≃ₐ[RatFunc K] Ω, Ine K O ν ∧
      ∀ r : Ω, r ^ (M : ℕ) = (algebraMap (RatFunc K) Ω RatFunc.X)⁻¹ → ν r = ζ * r := exists_inertia_root_X_inv_eq_mul

theorem decomposition_surjective_at_infinity : ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
    [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] (O : ValuationSubring Ω) (τ : Ω ≃ₐ[RatFunc K] Ω),
    ((∀ c : K, algebraMap K Ω c ∈ O) ∧ algebraMap (RatFunc K) Ω RatFunc.X ∉ O) →
    ∃ δ : Ω ≃ₐ[RatFunc K] Ω, (∀ z : Ω, z ∈ O ↔ δ z ∈ O) ∧ ∀ z : Ω, IsAlgebraic K z → δ z = τ z := exists_decomposition_lift_at_infinity

theorem canonical_generator_generates_inertia_at_infinity : ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
    [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] (O : ValuationSubring Ω)
    (ν : Ω ≃ₐ[RatFunc K] Ω) (ζ : ℕ+ → Ω),
    ((∀ c : K, algebraMap K Ω c ∈ O) ∧ algebraMap (RatFunc K) Ω RatFunc.X ∉ O) → Ine K O ν →
    (∀ M : ℕ+, IsPrimitiveRoot (ζ M) (M : ℕ)) →
    (∀ (M : ℕ+) (r : Ω), r ^ (M : ℕ) = (algebraMap (RatFunc K) Ω RatFunc.X)⁻¹ → ν r = ζ M * r) →
    ∀ γ : Ω ≃ₐ[RatFunc K] Ω, Ine K O γ ↔ γ ∈ ClosedCyclicSubgroup₂ ν := inertia_iff_mem_closedCyclic_at_infinity

theorem ge_can : ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
    [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] (O : ValuationSubring Ω) (a : Ω) (ζ : ℕ+ → Ω),
    IsPlaceOverPoint K O a → (∀ M : ℕ+, IsPrimitiveRoot (ζ M) (M : ℕ)) → (∀ M N : ℕ+, ζ (M * N) ^ (N : ℕ) = ζ M) →
    ∃ ν : Ω ≃ₐ[RatFunc K] Ω, Ine K O ν ∧
      ∀ (M : ℕ+) (r : Ω), r ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - a → ν r = ζ M * r := exists_inertia_compatible_roots_X_sub

theorem exists_canonical_generator_at_infinity : ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
    [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] (O : ValuationSubring Ω) (ζ : ℕ+ → Ω),
    ((∀ c : K, algebraMap K Ω c ∈ O) ∧ algebraMap (RatFunc K) Ω RatFunc.X ∉ O) →
    (∀ M : ℕ+, IsPrimitiveRoot (ζ M) (M : ℕ)) → (∀ M N : ℕ+, ζ (M * N) ^ (N : ℕ) = ζ M) →
    ∃ ν : Ω ≃ₐ[RatFunc K] Ω, Ine K O ν ∧
      ∀ (M : ℕ+) (r : Ω), r ^ (M : ℕ) = (algebraMap (RatFunc K) Ω RatFunc.X)⁻¹ → ν r = ζ M * r := exists_inertia_compatible_roots_X_inv

end
end AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
