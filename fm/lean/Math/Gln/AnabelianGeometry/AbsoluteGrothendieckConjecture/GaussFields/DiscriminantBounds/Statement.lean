import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.Derivations
import Mathlib

namespace AbsoluteGrothendieck.GaussFields.H0

open Polynomial

noncomputable section

def eulerBoundIntegrallyClosed : Prop :=
  ∀ (A K L : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K] [Algebra A K]
    [IsFractionRing A K] [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [FiniteDimensional K L] (x : L) (F : A[X]), F.Monic → aeval x F = 0 →
    Algebra.adjoin K {x} = ⊤ → ∀ z : L, IsIntegral A z →
      ∃ p : A[X], aeval x (derivative F) * z = aeval x p

def eulerBoundSpectralNorm : Prop :=
  ∀ (K L : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [Field L] [Algebra K L] [FiniteDimensional K L] (x : L) (F : K[X]), F.Monic →
    (∀ i, ‖F.coeff i‖ ≤ 1) → aeval x F = 0 → Algebra.adjoin K {x} = ⊤ →
    ∀ z : L, spectralNorm K L z ≤ 1 →
      ∃ p : K[X], (∀ i, ‖p.coeff i‖ ≤ 1) ∧ aeval x (derivative F) * z = aeval x p

def derivationExtensionBound : Prop :=
  ∀ (K L : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [Field L] [Algebra K L] [FiniteDimensional K L] (x : L) (F : K[X]), F.Monic →
    (∀ i, ‖F.coeff i‖ ≤ 1) → aeval x F = 0 → Algebra.adjoin K {x} = ⊤ →
    ∀ (D : Derivation ℤ K K), (∀ a : K, ‖a‖ ≤ 1 → ‖D a‖ ≤ 1) →
    ∀ (D' : Derivation ℤ L L), (∀ a : K, D' (algebraMap K L a) = algebraMap K L (D a)) →
    ∀ z : L, spectralNorm K L z ≤ 1 →
      spectralNorm K L (aeval x (derivative F) ^ 3 * D' z) ≤ 1

def finiteExtensionValueGroup : Prop :=
  ∀ (K L : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [Field L] [Algebra K L] [FiniteDimensional K L] (C : Subfield K), IsAlgClosed C →
    (∀ a : K, a ≠ 0 → ∃ c ∈ C, ‖a‖ = ‖c‖) →
    ∀ z : L, z ≠ 0 → ∃ c ∈ C, spectralNorm K L z = ‖c‖

def dlogExtensionBound : Prop :=
  ∀ (K L : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [Field L] [Algebra K L] [FiniteDimensional K L] (x : L) (F : K[X]), F.Monic →
    (∀ i, ‖F.coeff i‖ ≤ 1) → aeval x F = 0 → Algebra.adjoin K {x} = ⊤ →
    ∀ (C : Subfield K), IsAlgClosed C → (∀ a : K, a ≠ 0 → ∃ c ∈ C, ‖a‖ = ‖c‖) →
    ∀ (D : Derivation ℤ K K), (∀ a : K, ‖a‖ ≤ 1 → ‖D a‖ ≤ 1) → (∀ c ∈ C, D c = 0) →
    ∀ (D' : Derivation ℤ L L), (∀ a : K, D' (algebraMap K L a) = algebraMap K L (D a)) →
    ∀ f : L, f ≠ 0 →
      spectralNorm K L (aeval x (derivative F) ^ 3 * D' f / f) ≤ 1

abbrev gaussCompletionField (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] (d : ℕ) : Type :=
  GaussCompletion C d

def gaussEulerDerivation (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] (d : ℕ)
    (i : Fin (d + 1)) : Derivation ℤ (gaussCompletionField C d) (gaussCompletionField C d) :=
  gaussCompletionVar C d i • completedPartialDerivation i

def gaussFieldDerivationProperties : Prop :=
  ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] (d : ℕ),
    (∀ (i : Fin (d + 1)) (c : C), gaussEulerDerivation C d i (gaussCompletionConst C d c) = 0) ∧
    (∀ (i : Fin (d + 1)) (f : gaussCompletionField C d), ‖f‖ ≤ 1 → ‖gaussEulerDerivation C d i f‖ ≤ 1) ∧
    (∀ f : gaussCompletionField C d, f ≠ 0 → ∃ c : C, c ≠ 0 ∧ ‖f‖ = ‖c‖) ∧
    (∀ i j : Fin (d + 1), gaussEulerDerivation C d i (gaussCompletionVar C d j) = if i = j then gaussCompletionVar C d j else 0)

def gaussFieldExtensionBounds : Prop :=
  ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [CharZero C]
    [IsAlgClosed C] (d : ℕ) (FF : Type) [Field FF] [Algebra (gaussCompletionField C d) FF]
    [FiniteDimensional (gaussCompletionField C d) FF] (x : FF),
    spectralNorm (gaussCompletionField C d) FF x ≤ 1 → Algebra.adjoin (gaussCompletionField C d) {x} = ⊤ →
    aeval x (derivative (minpoly (gaussCompletionField C d) x)) ≠ 0 ∧
    (∀ z : FF, spectralNorm (gaussCompletionField C d) FF z ≤ 1 →
      ∃ p : (gaussCompletionField C d)[X], (∀ j, ‖p.coeff j‖ ≤ 1) ∧
        aeval x (derivative (minpoly (gaussCompletionField C d) x)) * z = aeval x p) ∧
    (∀ z : FF, z ≠ 0 → ∃ c : C, spectralNorm (gaussCompletionField C d) FF z = ‖c‖) ∧
    (∀ i : Fin (d + 1), ∃ D' : Derivation ℤ FF FF, ∀ f : gaussCompletionField C d,
      D' (algebraMap _ FF f) = algebraMap _ FF (gaussEulerDerivation C d i f)) ∧
    (∀ (i : Fin (d + 1)) (D' : Derivation ℤ FF FF), (∀ f : gaussCompletionField C d,
      D' (algebraMap _ FF f) = algebraMap _ FF (gaussEulerDerivation C d i f)) →
      (∀ z : FF, spectralNorm (gaussCompletionField C d) FF z ≤ 1 →
        spectralNorm (gaussCompletionField C d) FF
          (aeval x (derivative (minpoly (gaussCompletionField C d) x)) ^ 3 * D' z) ≤ 1) ∧
      (∀ f : FF, f ≠ 0 →
        spectralNorm (gaussCompletionField C d) FF
          (aeval x (derivative (minpoly (gaussCompletionField C d) x)) ^ 3 * D' f / f) ≤ 1))

end

end AbsoluteGrothendieck.GaussFields.H0
