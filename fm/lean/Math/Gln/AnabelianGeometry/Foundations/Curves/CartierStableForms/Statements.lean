import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part09
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part10
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part13

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def TwoFormFamilyAlongNeg : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → ∀ (Δ : CoordinateDerivation₂ C) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C T π →
    Fam p h (k0 K k Ω) Δ Δ T π (-π) (fun _ E => TensorDifferentials Δ Δ E)

def TwoFormNotNilpotent : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ (Δ : CoordinateDerivation₂ C) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C T π →
  ∀ (a : T.M) (D : C.Dv), T.Gen h (k0 K k Ω) a → HasThetaPullbackDatum C T π a D → StableCartierImage p Δ D ≠ {0} →
    ¬ DichotomyFirstCase p Δ Δ T (fun _ E => TensorDifferentials Δ Δ E) a (D, -D)

def ThetaPullbackAlongNeg : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ (a : T.M) (D : C.Dv), HasThetaPullbackDatum C T π a D → HasThetaPullbackDatum C T (-π) a (-D)

def GenericVanishingSpreads : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ (Δ : CoordinateDerivation₂ C) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C T π →
  ∀ ks : C.F → Ω, (∀ q ∈ B.LSp (2 • Δ.K₀), ∀ q' ∈ B.LSp (2 • Δ.K₀), ks (q + q') = ks q + ks q') →
    (∀ (c : Ω), ∀ q ∈ B.LSp (2 • Δ.K₀), ks (c • q) = c * ks q) →
    (∀ q ∈ B.LSp (2 • Δ.K₀), q ∈ C.FunctionSubfieldOver (k0 K k Ω) → ks q ∈ k0 K k Ω) →
  ∀ (a : T.M) (D : C.Dv), T.Gen h (k0 K k Ω) a → HasThetaPullbackDatum C T π a D →
    (∀ x ∈ StableCartierImage p Δ D, ∀ x' ∈ StableCartierImage p Δ (-D), ks (x * x') = 0) →
  ∀ (c : ℕ) (a' : T.M) (D' : C.Dv), T.Gen h (k0 K k Ω) a' → HasThetaPullbackDatum C T (fun V => p ^ c • π V) a' D' →
    ∀ t ∈ Submodule.span Ω (StableTensorDifferentials p Δ Δ (D', -D')), ks (LinearMap.mul' Ω C.F t) = 0

def NonzeroValueAtRationalForm : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → ∀ Δ : CoordinateDerivation₂ C,
  ∀ ks : C.F → Ω, (∀ q ∈ B.LSp (2 • Δ.K₀), ∀ q' ∈ B.LSp (2 • Δ.K₀), ks (q + q') = ks q + ks q') →
    (∀ (c : Ω), ∀ q ∈ B.LSp (2 • Δ.K₀), ks (c • q) = c * ks q) →
    (∃ q ∈ B.LSp (2 • Δ.K₀), ks q ≠ 0) →
    ∃ q ∈ B.LSp (2 • Δ.K₀), q ∈ C.FunctionSubfieldOver (k0 K k Ω) ∧ ks q ≠ 0

def SpecializationBetweenPoints : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (P₁ P₂ : C.CurvePlace₂), G2 C C (k0 K k Ω) P₁ P₂ →
    ∃ s : Sp Ω, s.IsSpecializationOver (C.ptF (k0 K k Ω) P₂) ∧ PlaceSpecializesTo C (k0 K k Ω) s P₁ P₂

end PadicSections.G.Mv
