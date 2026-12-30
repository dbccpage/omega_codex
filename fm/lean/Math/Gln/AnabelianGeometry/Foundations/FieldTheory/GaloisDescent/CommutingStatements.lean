import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisDescent.Defs

noncomputable section

namespace PadicSections
namespace G

def DescentCommutingHypotheses (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (S₁ : Finset (B.HPlace ka₁ K₁)) (S₂ : Finset (B.HPlace ka₂ K₂)) (g₁ g₂ : ℤ)
    (al : hcGal ka₂ K₂ l S₂ ≃ₜ* hcGal ka₁ K₁ l S₁)
    (th : hcM ka₂ K₂ l S₂ ≃+* hcM ka₁ K₁ l S₁) : Prop :=
  restrictedRamificationHypotheses p l ka₁ ka₂ K₁ K₂ S₁ S₂ g₁ g₂ al ∧
  ∃ al' : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l, liesOverGaloisIso al al' ∧ proLPreservesInertia al' ∧
  ∃ th' : proL ka₂ K₂ l ≃+* proL ka₁ K₁ l,
    (∀ (g : proLGeometricGroup ka₂ K₂ l) (x : proL ka₂ K₂ l), al' g (th' x) = th' (g x)) ∧
    ∀ (x : hcM ka₂ K₂ l S₂) (hx : (x : AlgebraicClosure K₂) ∈ proL ka₂ K₂ l),
      ((th x : hcM ka₁ K₁ l S₁) : AlgebraicClosure K₁) =
        ((th' ⟨x, hx⟩ : proL ka₁ K₁ l) : AlgebraicClosure K₁)

abbrev ForallDescentData (P : ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂]
    [Finite ka₂] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (S₁ : Finset (B.HPlace ka₁ K₁)) (S₂ : Finset (B.HPlace ka₂ K₂)) (g₁ g₂ : ℤ)
    (al : hcGal ka₂ K₂ l S₂ ≃ₜ* hcGal ka₁ K₁ l S₁)
    (th : hcM ka₂ K₂ l S₂ ≃+* hcM ka₁ K₁ l S₁), Prop) : Prop :=
  ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (S₁ : Finset (B.HPlace ka₁ K₁)) (S₂ : Finset (B.HPlace ka₂ K₂)) (g₁ g₂ : ℤ)
    (al : hcGal ka₂ K₂ l S₂ ≃ₜ* hcGal ka₁ K₁ l S₁)
    (th : hcM ka₂ K₂ l S₂ ≃+* hcM ka₁ K₁ l S₁),
    DescentCommutingHypotheses p l ka₁ ka₂ K₁ K₂ S₁ S₂ g₁ g₂ al th → P p l ka₁ ka₂ K₁ K₂ S₁ S₂ g₁ g₂ al th

def DescentCommutesGeometric : Prop :=
  ForallDescentData fun _ l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ S₁ S₂ _ _ al th =>
    ∀ g : hcGal ka₂ K₂ l S₂, hcActsAs ka₂ K₂ l S₂ g 0 →
      ∀ x, al g (th x) = th (g x)

def DescentFrobeniusLiftExists : Prop :=
  ForallDescentData fun _ l _ ka₂ _ K₂ _ _ _ _ _ _ _ _ _ S₂ _ _ _ _ =>
    ∃ ph : hcGal ka₂ K₂ l S₂, hcActsAs ka₂ K₂ l S₂ ph 1

def TwistedFrobeniusTrivialOnConstants : Prop :=
  ForallDescentData fun _ l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ S₁ S₂ _ _ al th =>
    ∀ ph : hcGal ka₂ K₂ l S₂, hcActsAs ka₂ K₂ l S₂ ph 1 →
      ∀ x : hcM ka₂ K₂ l S₂, (x : AlgebraicClosure K₂) ∈ constSet ka₂ (AlgebraicClosure K₂) →
        th.symm ((al ph).symm (th (ph x))) = x

def GeometricPartConjInvariant : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ)
    (S : Finset (B.HPlace ka K)) (g h : hcGal ka K l S),
    hcActsAs ka K l S g 0 → hcActsAs ka K l S (h * g * h⁻¹) 0

def GeometricCentralizerTrivial : Prop :=
  ∀ (p l : ℕ) (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (S : Finset (B.HPlace ka K)) (g : ℤ),
    p.Prime → l.Prime → l ≠ p → CharP ka p → B.IsFunField ka K → B.IsGenus ka K g →
    0 < 2 * g - 2 + hcDegS S →
    ∀ ψ : hcM ka K l S ≃+* hcM ka K l S,
      (∀ x : hcM ka K l S, (x : AlgebraicClosure K) ∈ constSet ka (AlgebraicClosure K) →
        ψ x = x) →
      (∀ h : hcGal ka K l S, hcActsAs ka K l S h 0 → ∀ x, ψ (h x) = h (ψ x)) →
      ∀ x, ψ x = x

def DescentCommutesOfGenerators : Prop :=
  ForallDescentData fun _ l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ S₁ S₂ _ _ al th =>
    (∀ g : hcGal ka₂ K₂ l S₂, hcActsAs ka₂ K₂ l S₂ g 0 → ∀ x, al g (th x) = th (g x)) →
    ∀ ph : hcGal ka₂ K₂ l S₂, hcActsAs ka₂ K₂ l S₂ ph 1 → (∀ x, al ph (th x) = th (ph x)) →
      ∀ (g : hcGal ka₂ K₂ l S₂) x, al g (th x) = th (g x)

end G
end PadicSections

end
