import Mathlib

namespace AbsoluteGrothendieck.GaussFields.ScalarCommutators

def kummerHilbert90Cochain : Prop :=
  ∀ (q m : ℕ) (F L C G : Type) [Field F] [Field L] [Field C] [Algebra F L]
    [FiniteDimensional F L] [Algebra L C] [Group G]
    (π : G →* (L ≃ₐ[F] L)) (ρ : G →* (C ≃+* C)) (ω : C) (B : G → G → ZMod q) (D : G → Lˣ),
    0 < q →
    Function.Surjective π →
    (∀ (g : G) (x : L), ρ g (algebraMap L C x) = algebraMap L C (π g x)) →
    (∀ z : C, ∃ y : C, y ^ q = z) →
    IsPrimitiveRoot ω q →
    (∀ g : G, ρ g ω = ω) →
    (∀ σ τ : G, π σ = π τ → D σ = D τ) →
    (∀ σ τ : G, algebraMap L C ((D σ : L) * π σ (D τ : L)) =
        ω ^ (((m : ZMod q) * B σ τ).val) * algebraMap L C (D (σ * τ) : L)) →
    ∃ (n : G → ZMod q) (α : C), α ^ q ∈ Set.range (algebraMap L C) ∧
      (∀ σ τ : G, π σ = π τ → ρ σ α = ρ τ α → n σ = n τ) ∧
      ∀ σ τ : G, n τ - n (σ * τ) + n σ = (m : ZMod q) * B σ τ

def semilinearDeterminantCochain : Prop :=
  ∀ (m : ℕ) (F L M G : Type) [Field F] [Field L] [Algebra F L] [AddCommGroup M] [Module L M]
    [Module.Finite L M] [Group G]
    (π : G →* (L ≃ₐ[F] L)) (T : G → M →+ M) (c : G → G → L),
    Module.finrank L M = m →
    (∀ σ : G, Function.Bijective (T σ)) →
    (∀ (σ : G) (a : L) (x : M), T σ (a • x) = π σ a • T σ x) →
    (∀ (σ τ : G) (x : M), T σ (T τ x) = c σ τ • T (σ * τ) x) →
    ∃ D : G → Lˣ, (∀ σ τ : G, (∀ x : M, T σ x = T τ x) → D σ = D τ) ∧
      ∀ σ τ : G, (D σ : L) * π σ (D τ : L) = c σ τ ^ m * (D (σ * τ) : L)

def scalarCommutatorCochain : Prop :=
  ∀ (q m : ℕ) (F L C M G : Type) [Field F] [Field L] [Field C] [Algebra F L]
    [FiniteDimensional F L] [Algebra L C] [AddCommGroup M] [Module L M] [Module.Finite L M]
    [Group G]
    (π : G →* (L ≃ₐ[F] L)) (ρ : G →* (C ≃+* C)) (ω : C) (B : G → G → ZMod q)
    (T : G → M →+ M) (c : G → G → L),
    0 < q →
    Function.Surjective π →
    (∀ (g : G) (x : L), ρ g (algebraMap L C x) = algebraMap L C (π g x)) →
    (∀ z : C, ∃ y : C, y ^ q = z) →
    IsPrimitiveRoot ω q →
    (∀ g : G, ρ g ω = ω) →
    Module.finrank L M = m →
    (∀ σ : G, Function.Bijective (T σ)) →
    (∀ σ τ : G, π σ = π τ → ∀ x : M, T σ x = T τ x) →
    (∀ (σ : G) (a : L) (x : M), T σ (a • x) = π σ a • T σ x) →
    (∀ (σ τ : G) (x : M), T σ (T τ x) = c σ τ • T (σ * τ) x) →
    (∀ σ τ : G, algebraMap L C (c σ τ) = ω ^ (B σ τ).val) →
    ∃ (n : G → ZMod q) (α : C), α ^ q ∈ Set.range (algebraMap L C) ∧
      (∀ σ τ : G, π σ = π τ → ρ σ α = ρ τ α → n σ = n τ) ∧
      ∀ σ τ : G, n τ - n (σ * τ) + n σ = (m : ZMod q) * B σ τ

end AbsoluteGrothendieck.GaussFields.ScalarCommutators
