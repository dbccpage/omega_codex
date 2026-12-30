import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceProL.Statement

noncomputable section

namespace PadicSections
namespace G

def FrobeniusReciprocityCount : Prop :=
  ∀ (Ga : Type) [Group Ga] [Finite Ga] (x : Ga) (ψ : Subgroup.zpowers x →* ℂˣ) (z : Ga),
    inducedCharacterFromCyclic x ψ z = (Nat.card (Subgroup.zpowers x) : ℂ) *
      ∑ᶠ q ∈ {q : Ga ⧸ Subgroup.zpowers x | z • q = q},
        (if h : (Quotient.out q)⁻¹ * z * Quotient.out q ∈ Subgroup.zpowers x then
          ((ψ ⟨_, h⟩ : ℂˣ) : ℂ) else 0)

def InducedCharactersKummerRealization : Prop :=
  ∀ (F A R : Type) [Field F] [Field A] [Algebra F A] [IsAlgClosed A] [Algebra.IsAlgebraic F A]
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra R F] [IsFractionRing R F]
    [Algebra R A] [IsScalarTower R F A]
    (n : ℕ), 1 ≤ n → ∀ ζ : F, IsPrimitiveRoot ζ n →
    ∀ (M : Subgroup (A ≃ₐ[F] A)) [M.Normal], IsOpen (M : Set (A ≃ₐ[F] A)) →
    ∀ (x : A ≃ₐ[F] A) (ψ : Subgroup.zpowers (QuotientGroup.mk x : (A ≃ₐ[F] A) ⧸ M) →* ℂˣ),
      (∀ z, ψ z ^ n = 1) →
    ∃ P Bq : Polynomial R, P.Monic ∧ (P.map (algebraMap R A)).Separable ∧
      (∀ α, (P.map (algebraMap R A)).eval α = 0 → (Bq.map (algebraMap R A)).eval α ≠ 0) ∧
      (∀ y ∈ M, ∀ α, (P.map (algebraMap R A)).eval α = 0 → y α = α) ∧
    ∃ (ν : Multiplicative (ZMod n) →* ℂˣ) (c : ℂ), ∀ y : A ≃ₐ[F] A,
      ∀ w : A → A, (∀ α, (P.map (algebraMap R A)).eval α = 0 →
          w α ^ n = (Bq.map (algebraMap R A)).eval α) →
      ∀ k : A → Multiplicative (ZMod n), (∀ α, (P.map (algebraMap R A)).eval α = 0 → y α = α →
          y (w α) = algebraMap F A ζ ^ (Multiplicative.toAdd (k α)).val * w α) →
      inducedCharacterFromCyclic (QuotientGroup.mk x : (A ≃ₐ[F] A) ⧸ M) ψ (QuotientGroup.mk y) =
        c * ∑ᶠ α ∈ {α | (P.map (algebraMap R A)).eval α = 0 ∧ y α = α}, ((ν (k α) : ℂˣ) : ℂ)

end G
end PadicSections

end
