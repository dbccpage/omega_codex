import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityPrimePower.Defs

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

variable {K : Type} [Field K]

def IsCharacterCover {l : ℕ} [Fact l.Prime] (p : ℕ) (et : GK K →* (PadicAlgCl l)ˣ) (N : Subfield (Cl K)) :
    Prop :=
  constantExtensionSubfield p K ≤ N ∧ (∀ s : GK K, ∀ z ∈ N, s z ∈ N) ∧
    (∀ s ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K), (∀ z ∈ N, s z = z) ↔ et s = 1) ∧
    ∃ T : Set (Cl K), T.Finite ∧
      N = Subfield.closure (Set.range (algebraMap K (Cl K)) ∪ (ClosureConstantField (K := K) p : Set (Cl K)) ∪ T)

theorem isCharacterCover_k {l : ℕ} [Fact l.Prime] {p : ℕ} {et : GK K →* (PadicAlgCl l)ˣ} {N : Subfield (Cl K)}
    (h : IsCharacterCover p et N) : ClosureConstantField (K := K) p ≤ N := (constantExtensionSubfield_k p K).trans h.1

def characterCoverAlgebra {p : ℕ} {N : Subfield (Cl K)} (h : constantExtensionSubfield p K ≤ N) : Algebra (constantExtensionSubfield p K) N :=
  (Subfield.inclusion h).toAlgebra

def coverValuationLiesOver {p : ℕ} {N : Subfield (Cl K)} (P' : ValuationSubring N) (P : ValuationSubring (constantExtensionSubfield p K)) :
    Prop :=
  ∀ z : Cl K, ∀ (hzL : z ∈ constantExtensionSubfield p K) (hzN : z ∈ N), (⟨z, hzN⟩ : N) ∈ P' ↔ (⟨z, hzL⟩ : constantExtensionSubfield p K) ∈ P

def CharacterCoverExists : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ et : GK K →* (PadicAlgCl l)ˣ, IsOpen ((et.ker : Subgroup (GK K)) : Set (GK K)) →
    (∀ w : ValuationSubring (Cl K), w ≠ ⊤ → ∀ i, InertAt i w → et i = 1) →
    (∃ e : ℕ, ∀ g, et g ^ (p ^ e) = 1) →
    ∃ N : Subfield (Cl K), IsCharacterCover p et N

def CharacterIndexDescendsToCover : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ et : GK K →* (PadicAlgCl l)ˣ, IsOpen ((et.ker : Subgroup (GK K)) : Set (GK K)) →
    (∀ w : ValuationSubring (Cl K), w ≠ ⊤ → ∀ i, InertAt i w → et i = 1) →
    (∃ e : ℕ, ∀ g, et g ^ (p ^ e) = 1) →
  ∀ N : Subfield (Cl K), IsCharacterCover p et N →
  ∀ w w' : ValuationSubring (Cl K), w ≠ ⊤ → w' ≠ ⊤ →
    w.comap (algebraMap N (Cl K)) = w'.comap (algebraMap N (Cl K)) → valuationCharacterIndex p et w = valuationCharacterIndex p et w'

def CharacterCoverNormOrder : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ et : GK K →* (PadicAlgCl l)ˣ, IsOpen ((et.ker : Subgroup (GK K)) : Set (GK K)) →
    (∀ w : ValuationSubring (Cl K), w ≠ ⊤ → ∀ i, InertAt i w → et i = 1) →
    (∃ e : ℕ, ∀ g, et g ^ (p ^ e) = 1) →
  ∀ (N : Subfield (Cl K)) (hN : IsCharacterCover p et N),
    letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
    letI := SubfieldInclusionAlgebra (isCharacterCover_k hN)
    letI := characterCoverAlgebra hN.1
  ∀ b : N, b ≠ 0 → ∀ (Db : B.HDiv (ClosureConstantField (K := K) p) N) (Da : B.HDiv (ClosureConstantField (K := K) p) (constantExtensionSubfield p K)),
    B.IsDivOf (ClosureConstantField (K := K) p) N b Db →
    B.IsDivOf (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) (Algebra.norm (constantExtensionSubfield p K) b) Da →
  ∀ (P : B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K)) (S : Finset (B.HPlace (ClosureConstantField (K := K) p) N)),
    (∀ P', P' ∈ S ↔ coverValuationLiesOver P'.1 P.1) → Da P = ∑ P' ∈ S, Db P'

def CharacterCoverTsenNorm : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ et : GK K →* (PadicAlgCl l)ˣ, IsOpen ((et.ker : Subgroup (GK K)) : Set (GK K)) →
    (∀ w : ValuationSubring (Cl K), w ≠ ⊤ → ∀ i, InertAt i w → et i = 1) →
    (∃ e : ℕ, ∀ g, et g ^ (p ^ e) = 1) →
  ∀ (N : Subfield (Cl K)) (hN : IsCharacterCover p et N),
    letI := characterCoverAlgebra hN.1
  ∀ a : constantExtensionSubfield p K, a ≠ 0 → ∃ b : N, b ≠ 0 ∧ Algebra.norm (constantExtensionSubfield p K) b = a

def CharacterCoverNormEquivariant : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ et : GK K →* (PadicAlgCl l)ˣ, IsOpen ((et.ker : Subgroup (GK K)) : Set (GK K)) →
    (∀ w : ValuationSubring (Cl K), w ≠ ⊤ → ∀ i, InertAt i w → et i = 1) →
    (∃ e : ℕ, ∀ g, et g ^ (p ^ e) = 1) →
  ∀ (N : Subfield (Cl K)) (hN : IsCharacterCover p et N),
    letI := characterCoverAlgebra hN.1
  ∀ (s : GK K) (b : N), ((Algebra.norm (constantExtensionSubfield p K) (⟨s b, hN.2.1 s b b.2⟩ : N) : constantExtensionSubfield p K) : Cl K) =
    s ((Algebra.norm (constantExtensionSubfield p K) b : constantExtensionSubfield p K) : Cl K)

def CharacterCoverHilbertNinety : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ et : GK K →* (PadicAlgCl l)ˣ, IsOpen ((et.ker : Subgroup (GK K)) : Set (GK K)) →
    (∀ w : ValuationSubring (Cl K), w ≠ ⊤ → ∀ i, InertAt i w → et i = 1) →
    (∃ e : ℕ, ∀ g, et g ^ (p ^ e) = 1) →
  ∀ (N : Subfield (Cl K)) (hN : IsCharacterCover p et N),
    letI := characterCoverAlgebra hN.1
  ∀ σ ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K), (∀ s ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K), ∃ k : ℕ, et s = et σ ^ k) →
  ∀ z : N, Algebra.norm (constantExtensionSubfield p K) z = 1 →
    ∃ h : N, h ≠ 0 ∧ (z : Cl K) * h = σ (h : Cl K)

end FunctionFieldLFunctionRoots
end G
end PadicSections
