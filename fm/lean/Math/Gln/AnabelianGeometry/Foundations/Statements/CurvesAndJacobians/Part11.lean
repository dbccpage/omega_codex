import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part07
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.TensorFunctionFields
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part10

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def CurveJacobianStatementA : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ a : T.M, T.Gen h (k0 K k Ω) a → ∀ S : Finset Ω, (∀ c ∈ S, ∃ e : ℕ, c ^ (p ^ e) ∈ k0 K k Ω ⊔ T.fl a) →
    (0 : Ω) ∉ S → ∃ (n : ℕ) (f : T.M → Ω), f ∈ T.Sec (k0 K k Ω) n 0 ∧ 2 ≤ n ∧ f ≠ 0 ∧
      ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → f (T.red s a) ≠ 0 → ∀ c ∈ S, s.w.valuation c = 1

def CurvePairFirstProperty : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ (a : T.M) (D : C.Dv), T.Gen h (k0 K k Ω) a → HasThetaPullbackDatum C T π a D → ∀ e : ℕ,
    ∃ (n : ℕ) (f : T.M → Ω), f ∈ T.Sec (k0 K k Ω) n 0 ∧ 2 ≤ n ∧ f ≠ 0 ∧
      ∀ (τ : T.M) (D' : C.Dv), f τ ≠ 0 → HasThetaPullbackDatum C T π τ D' →
        Module.finrank Ω (Submodule.span Ω ((Δ.CartierOperator p)^[e] '' (Δ.FormsWithBoundedPoles (p ^ e • D') : Set C.F))) =
          Module.finrank Ω (Submodule.span Ω ((Δ.CartierOperator p)^[e] '' (Δ.FormsWithBoundedPoles (p ^ e • D) : Set C.F)))

def CurvePairSecondProperty : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel →
  ∀ (P₁ V₁ : C₁.CurvePlace₂) (P₂ V₂ : C₂.CurvePlace₂), G2 C₁ C₂ (k0 K k Ω) P₁ P₂ → C₁.IsRationalPointOver (k0 K k Ω) V₁ → C₂.IsRationalPointOver (k0 K k Ω) V₂ →
  ∀ φ ∈ C₁.FunctionSubfieldOver (C₂.ptF (k0 K k Ω) P₂),
    ((∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) ∧ PlaceSpecializesTo C₁ (k0 K k Ω) s P₁ V₁ ∧ PlaceSpecializesTo C₂ (k0 K k Ω) s P₂ V₂ → C₁.vl P₁ φ ∈ s.w) ↔
      ∀ (s : Sp Ω) (u : ValuationSubring C₁.F) (rd : u →+* C₁.F) (rp : C₁.CurvePlace₂ → C₁.CurvePlace₂), s.IsSpecializationOver (k0 K k Ω) →
        C₁.IsCurveReductionAlong (k0 K k Ω) s u rd rp → PlaceSpecializesTo C₂ (k0 K k Ω) s P₂ V₂ → φ ∈ u ∧ ∀ x, rp x = V₁ → φ ∈ x.1) ∧
    ((∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) ∧ PlaceSpecializesTo C₁ (k0 K k Ω) s P₁ V₁ ∧ PlaceSpecializesTo C₂ (k0 K k Ω) s P₂ V₂ → C₁.vl P₁ φ ∈ s.w) →
      ∃ c ∈ k0 K k Ω, ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) ∧ PlaceSpecializesTo C₁ (k0 K k Ω) s P₁ V₁ ∧ PlaceSpecializesTo C₂ (k0 K k Ω) s P₂ V₂ →
        s.SpecializesTo₂ (C₁.vl P₁ φ) c)

def CurveFieldExtensionProperty : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C, IsNonHyperellipticGenusGeThree C →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, B.LSp (n • Δ.K₀) = B.LSp Δ.K₀ ^ n

def CurvePairThirdProperty : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C, ∀ D : C.Dv, 2 * (C.g : ℤ) - 2 < p * D.deg →
    (Δ.CartierOperator p) '' (Δ.FormsWithBoundedPoles (p • D) : Set C.F) = Δ.FormsWithBoundedPoles D

def CurvePairFourthProperty : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ (m : ℕ) (P : C.CurvePlace₂) (x a : T.M) (D : C.Dv), ¬ p ∣ m → C.IsGenericPointOver (k0 K k Ω) P →
    π P = ZarhinThetaJacobians.cl T (m • x) → a ∈ T.TorsionPreimageSubgroup m → HasThetaPullbackDatum C T π a D →
    (D ∈ B.Prin Ω C.F ↔ ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ C.ptF (k0 K k Ω) P, σ c = c) →
      T.ee m (σ • x - x) a = 1)


end PadicSections.G.Mv
