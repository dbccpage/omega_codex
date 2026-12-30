import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part09
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part10

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def GenericPowerRootModuloLattice : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (c : ℕ) (a : T.M), T.Gen h (k0 K k Ω) a →
    ∃ a' : T.M, T.Gen h (k0 K k Ω) a' ∧ p ^ c • a' - a ∈ T.Λ

def DivisorClassAlongMultiple : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ (n : ℕ) (a a' : T.M) (D : C.Dv), 1 ≤ n → HasThetaPullbackDatum C T π a D → n • a' - a ∈ T.Λ →
    HasThetaPullbackDatum C T (fun V => n • π V) a' D

def MorphismAlongMultiple : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ n : ℕ, Mor k C T (fun V => n • π V)

def ExistsGenericPointPair : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel →
  ∃ (P₁ : C₁.CurvePlace₂) (P₂ : C₂.CurvePlace₂), G2 C₁ C₂ (k0 K k Ω) P₁ P₂

def BiformSpaceFiniteDimensional : Prop :=
  ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel →
  ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (D : C₁.Dv × C₂.Dv), Module.Finite Ω (TensorDifferentials Δ₁ Δ₂ D)

def DivisionPointsFinite : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ m : ℕ, ¬ p ∣ m → ∀ z : ZarhinThetaJacobians.ThetaQuotientGroup T, {x : ZarhinThetaJacobians.ThetaQuotientGroup T | m • x = z}.Finite

def PositiveDimensionOfOne : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T),
    SumMapGenericallyInjective C₁ C₂ (k0 K k Ω) T π₁ π₂ → 1 ≤ h

end PadicSections.G.Mv
