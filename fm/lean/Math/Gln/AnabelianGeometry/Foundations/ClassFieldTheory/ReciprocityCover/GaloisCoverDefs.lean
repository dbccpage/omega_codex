import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityCover.Defs

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

variable {K : Type} [Field K]

def IsSeparableCharacterCover {l : ℕ} [Fact l.Prime] (p : ℕ) (et : GK K →* (PadicAlgCl l)ˣ) (N : Subfield (Cl K)) :
    Prop :=
  IsCharacterCover p et N ∧ ∀ h : constantExtensionSubfield p K ≤ N,
    letI := characterCoverAlgebra h
    FiniteDimensional (constantExtensionSubfield p K) N ∧ IsGalois (constantExtensionSubfield p K) N ∧
      ∀ τ : N ≃ₐ[constantExtensionSubfield p K] N, ∃ s ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K), ∀ z : N, ((τ z : N) : Cl K) = s (z : Cl K)

def SeparableCoverExists : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ et : GK K →* (PadicAlgCl l)ˣ, IsOpen ((et.ker : Subgroup (GK K)) : Set (GK K)) →
    (∀ w : ValuationSubring (Cl K), w ≠ ⊤ → ∀ i, InertAt i w → et i = 1) →
    (∃ e : ℕ, ∀ g, et g ^ (p ^ e) = 1) →
    ∃ N : Subfield (Cl K), IsSeparableCharacterCover p et N

def SeparableCoverNormOrder : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ et : GK K →* (PadicAlgCl l)ˣ, IsOpen ((et.ker : Subgroup (GK K)) : Set (GK K)) →
    (∀ w : ValuationSubring (Cl K), w ≠ ⊤ → ∀ i, InertAt i w → et i = 1) →
    (∃ e : ℕ, ∀ g, et g ^ (p ^ e) = 1) →
  ∀ (N : Subfield (Cl K)) (hN : IsSeparableCharacterCover p et N),
    letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
    letI := SubfieldInclusionAlgebra (isCharacterCover_k hN.1)
    letI := characterCoverAlgebra hN.1.1
  ∀ b : N, b ≠ 0 → ∀ (Db : B.HDiv (ClosureConstantField (K := K) p) N) (Da : B.HDiv (ClosureConstantField (K := K) p) (constantExtensionSubfield p K)),
    B.IsDivOf (ClosureConstantField (K := K) p) N b Db →
    B.IsDivOf (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) (Algebra.norm (constantExtensionSubfield p K) b) Da →
  ∀ P : B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K),
    Da P = ∑ P' ∈ Db.support.filter (fun P' => coverValuationLiesOver P'.1 P.1), Db P'

def SeparableCoverTsenNorm : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ et : GK K →* (PadicAlgCl l)ˣ, IsOpen ((et.ker : Subgroup (GK K)) : Set (GK K)) →
    (∀ w : ValuationSubring (Cl K), w ≠ ⊤ → ∀ i, InertAt i w → et i = 1) →
    (∃ e : ℕ, ∀ g, et g ^ (p ^ e) = 1) →
  ∀ (N : Subfield (Cl K)) (hN : IsSeparableCharacterCover p et N),
    letI := characterCoverAlgebra hN.1.1
  ∀ a : constantExtensionSubfield p K, a ≠ 0 → ∃ b : N, b ≠ 0 ∧ Algebra.norm (constantExtensionSubfield p K) b = a

def SeparableCoverNormEquivariant : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ et : GK K →* (PadicAlgCl l)ˣ, IsOpen ((et.ker : Subgroup (GK K)) : Set (GK K)) →
    (∀ w : ValuationSubring (Cl K), w ≠ ⊤ → ∀ i, InertAt i w → et i = 1) →
    (∃ e : ℕ, ∀ g, et g ^ (p ^ e) = 1) →
  ∀ (N : Subfield (Cl K)) (hN : IsSeparableCharacterCover p et N),
    letI := characterCoverAlgebra hN.1.1
  ∀ (s : GK K) (b : N), ((Algebra.norm (constantExtensionSubfield p K) (⟨s b, hN.1.2.1 s b b.2⟩ : N) : constantExtensionSubfield p K) : Cl K) =
    s ((Algebra.norm (constantExtensionSubfield p K) b : constantExtensionSubfield p K) : Cl K)

def SeparableCoverHilbertNinety : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ et : GK K →* (PadicAlgCl l)ˣ, IsOpen ((et.ker : Subgroup (GK K)) : Set (GK K)) →
    (∀ w : ValuationSubring (Cl K), w ≠ ⊤ → ∀ i, InertAt i w → et i = 1) →
    (∃ e : ℕ, ∀ g, et g ^ (p ^ e) = 1) →
  ∀ (N : Subfield (Cl K)) (hN : IsSeparableCharacterCover p et N),
    letI := characterCoverAlgebra hN.1.1
  ∀ σ ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K), (∀ s ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K), ∃ k : ℕ, et s = et σ ^ k) →
  ∀ z : N, Algebra.norm (constantExtensionSubfield p K) z = 1 →
    ∃ h : N, h ≠ 0 ∧ (z : Cl K) * h = σ (h : Cl K)

end FunctionFieldLFunctionRoots
end G
end PadicSections
