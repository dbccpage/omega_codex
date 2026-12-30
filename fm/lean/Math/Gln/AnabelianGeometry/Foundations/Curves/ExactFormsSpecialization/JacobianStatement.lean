import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.ValueSpecialization

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def JacobianSpecializationKillsParameters : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → HasJacobianThetaData p K k Ω C → ∀ Q, IsNonspecialPointFamily C (k0 K k Ω) Q → ∀ τ, IsLocalParameterFamily C (k0 K k Ω) Q τ →
    ∀ P, C.IsIndependentGenericPoints (k0 K k Ω) P → ∀ l, IsRiemannRochSpanningFamily C (k0 K k Ω) p Q l → ∀ σ T,
      IsNonzeroMinorRowSplit (FullCoeffValueMatrix p τ Q l) σ T → ∀ z : Fin p, (z : ℕ) = 0 →
      ∀ sp₀, SpecializesValues C (k0 K k Ω) p Q P sp₀ → ∀ sp' : Sp Ω, sp'.IsSpecializationOver (k0 K k Ω) →
        (∀ a ∈ GenericValueRing C (k0 K k Ω) p Q P, a ∈ sp'.w) →
        (∀ a ∈ GenericValueRing C (k0 K k Ω) p Q P, sp'.SpecializesTo₂ a 0 → sp₀.SpecializesTo₂ a 0) →
        (∀ i, sp'.SpecializesTo₂ ((AnnihilatingRowsColumnBlock (FullCoeffValueMatrix p τ P l) σ T z).mulVec (LocalParameterValues τ P) i) 0) →
        ∀ i, sp'.SpecializesTo₂ (LocalParameterValues τ P i) 0

def JacobianParameterMemRadical : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → HasJacobianThetaData p K k Ω C → ∀ Q, IsNonspecialPointFamily C (k0 K k Ω) Q → ∀ τ, IsLocalParameterFamily C (k0 K k Ω) Q τ →
    ∀ P, C.IsIndependentGenericPoints (k0 K k Ω) P → ∀ l, IsRiemannRochSpanningFamily C (k0 K k Ω) p Q l → ∀ σ T,
      IsNonzeroMinorRowSplit (FullCoeffValueMatrix p τ Q l) σ T → ∀ z : Fin p, (z : ℕ) = 0 →
      ∃ s ∈ GenericValueRing C (k0 K k Ω) p Q P,
        (∀ sp, SpecializesValues C (k0 K k Ω) p Q P sp → ∃ c ≠ 0, sp.SpecializesTo₂ s c) ∧
        ∃ (M : ℕ) (b : Matrix (Fin C.g) (Fin C.g) Ω), 1 ≤ M ∧
          (∀ r t, b r t ∈ GenericValueRing C (k0 K k Ω) p Q P) ∧
          ∀ i, s * LocalParameterValues τ P i ^ M =
            (Matrix.mulVec b (Matrix.mulVec (AnnihilatingRowsColumnBlock (FullCoeffValueMatrix p τ P l) σ T z) (LocalParameterValues τ P))) i

def JacobianCoeffMatrixInvertible : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → HasJacobianThetaData p K k Ω C → ∀ Q, IsNonspecialPointFamily C (k0 K k Ω) Q → ∀ τ, IsLocalParameterFamily C (k0 K k Ω) Q τ →
    ∀ P, C.IsIndependentGenericPoints (k0 K k Ω) P → ∀ l, IsRiemannRochSpanningFamily C (k0 K k Ω) p Q l →
      (FrobeniusCoeffMatrix p τ P l).det ≠ 0

def JacobianCoeffFullRank : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → HasJacobianThetaData p K k Ω C → ∀ Δ : CoordinateDerivation₂ C,
  ∀ Q, IsNonspecialPointFamily C (k0 K k Ω) Q → ∀ τ, IsLocalParameterFamily C (k0 K k Ω) Q τ →
    ∀ P, C.IsIndependentGenericPoints (k0 K k Ω) P →
    ∀ h ∈ B.LSp (p • C.PlaceSumDivisor₂ Q),
    (∀ (i : Fin C.g) (j : Fin p), (j : ℕ) ≠ 0 →
      FrobeniusBasisCoeff p (τ i) h j ∈ (P i).1 ∧ C.vl (P i) (FrobeniusBasisCoeff p (τ i) h j) = 0) →
    Δ.dr h = 0

def JacobianExactFormVanishing : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → HasJacobianThetaData p K k Ω C → ∀ Δ : CoordinateDerivation₂ C,
  ∀ Q, IsNonspecialPointFamily C (k0 K k Ω) Q → ∀ P, C.IsIndependentGenericPoints (k0 K k Ω) P →
    ∀ h ∈ B.LSp (p • C.PlaceSumDivisor₂ Q), Δ.dr h ∈ Δ.FormsWithBoundedPoles (p • (C.PlaceSumDivisor₂ Q - C.PlaceSumDivisor₂ P)) → Δ.dr h = 0

def JacobianNoExactFormGenericPoints : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → HasJacobianThetaData p K k Ω C → ∀ Δ : CoordinateDerivation₂ C,
  ∀ Q, IsNonspecialPointFamily C (k0 K k Ω) Q → ∀ P, C.IsIndependentGenericPoints (k0 K k Ω) P → HasNoExactForm Δ p (C.PlaceSumDivisor₂ Q - C.PlaceSumDivisor₂ P)

end PadicSections.G
