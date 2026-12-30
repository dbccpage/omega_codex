import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part07
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.TensorFunctionFields

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def TensorDifferentialAuxiliaryA : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂),
  (∃! c : TensorFunctionField C₁ C₂ →+ TensorFunctionField C₁ C₂, ∀ (x : C₁.F) (x' : C₂.F),
    c (x ⊗ₜ[Ω] x') = Δ₁.CartierOperator p x ⊗ₜ[Ω] Δ₂.CartierOperator p x') ∧
  ∀ σ : Ω ≃ₐ[K] Ω, ∃! c : TensorFunctionField C₁ C₂ →+ TensorFunctionField C₁ C₂, ∀ (x : C₁.F) (x' : C₂.F),
    c (x ⊗ₜ[Ω] x') = (C₁.lift σ).σ x ⊗ₜ[Ω] (C₂.lift σ).σ x'

def CurveJacobianStatementD : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → T8 T p h (k0 K k Ω) → TorsionZeroCountBound T p h (k0 K k Ω) →
  ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C₁ T π₁ → Mor k C₂ T π₂ →
  ∀ (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), SumMapGenericallyInjective C₁ C₂ (k0 K k Ω) T π₁ π₂ → HasFiniteMultipleSumFibres C₁ C₂ T π₁ π₂ →
    Fam p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U → SubspaceFamilyDichotomy p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U

def SSd : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → T8 T p h (k0 K k Ω) → TorsionZeroCountBound T p h (k0 K k Ω) →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ (Δ : CoordinateDerivation₂ C) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C T π →
  ∀ (U : T.M → C.Dv × C.Dv → Submodule Ω (TensorFunctionField C C)), SumMapGenericallyInjective C C (k0 K k Ω) T π (-π) → Find C T π (-π) →
    Fam p h (k0 K k Ω) Δ Δ T π (-π) U → SubspaceFamilyDichotomy p h (k0 K k Ω) Δ Δ T π (-π) U

def TensorDifferentialAuxiliaryB : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → T8 T p h (k0 K k Ω) → TorsionZeroCountBound T p h (k0 K k Ω) →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ (Δ : CoordinateDerivation₂ C) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C T π →
  SumMapGenericallyInjective C C (k0 K k Ω) T π (-π) → Find C T π (-π) →
  ∀ ks : C.F → Ω, (∀ q ∈ B.LSp (2 • Δ.K₀), ∀ q' ∈ B.LSp (2 • Δ.K₀), ks (q + q') = ks q + ks q') →
    (∀ (c : Ω), ∀ q ∈ B.LSp (2 • Δ.K₀), ks (c • q) = c * ks q) →
    (∃ q ∈ B.LSp (2 • Δ.K₀), ks q ≠ 0) →
    (∀ q ∈ B.LSp (2 • Δ.K₀), q ∈ C.FunctionSubfieldOver (k0 K k Ω) → ks q ∈ k0 K k Ω) →
  ∀ (a : T.M) (D : C.Dv), T.Gen h (k0 K k Ω) a → HasThetaPullbackDatum C T π a D → StableCartierImage p Δ D ≠ {0} →
    ∃ x ∈ StableCartierImage p Δ D, ∃ x' ∈ StableCartierImage p Δ (-D), ks (x * x') ≠ 0

def TensorDifferentialAuxiliaryC : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → T8 T p h (k0 K k Ω) → TorsionZeroCountBound T p h (k0 K k Ω) →
  ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C₁ T π₁ → Mor k C₂ T π₂ →
  ∀ (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), Fam p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U →
    (∃ (a : T.M) (D : C₁.Dv × C₂.Dv), T.Gen h (k0 K k Ω) a ∧ K2 T π₁ π₂ a D ∧ ¬ DichotomyFirstCase p Δ₁ Δ₂ T U a D) →
    ∃ c : ℕ, Gd p h (k0 K k Ω) Δ₁ Δ₂ T (fun V => p ^ c • π₁ V) (fun V => p ^ c • π₂ V)
      (fun a D => U (p ^ c • a) D ⊓ Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ D))

def CurveJacobianStatementE : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ L : IntermediateField K Ω, k0 K k Ω ≤ L → ∀ (D : C.Dv) (n : ℕ) (ε : Fin n → C.F) (x : C.F),
    x ∈ C.FunctionSubfieldOver L → (∀ i, ε i ∈ C.FunctionSubfieldOver L) →
    (∀ (V : C.CurvePlace₂) (τ : C.F), ¬ C.IsRationalPointOver (k0 K k Ω) V → B.IsUnif V τ →
      V.1.valuation x ≤ V.1.valuation τ ^ (-D V) ∧ ∃ i, V.1.valuation (ε i) = V.1.valuation τ ^ (-D V)) →
    ∃ r : Fin n → C.F, (∀ i, r i ∈ Subring.closure ((C.FunctionSubfieldOver (k0 K k Ω) : Set C.F) ∪
      algebraMap Ω C.F '' (L : Set Ω))) ∧ x = ∑ i, r i * ε i

def TensorDifferentialAuxiliaryD : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (L : IntermediateField K Ω) (n : ℕ) (A : T.M), IsAlgClosedFiniteTrdeg L → k0 K k Ω ≤ L → 2 ≤ n → T.IsFixedOverSubfield (k0 K k Ω) A →
    T.Sec L n A ⊆ Submodule.span L (T.Sec (k0 K k Ω) n A)

end PadicSections.G.Mv
