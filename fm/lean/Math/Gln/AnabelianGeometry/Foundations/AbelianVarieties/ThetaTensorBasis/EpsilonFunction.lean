import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaTensorSpan.SpanFromBasis

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ThetaBasisStatements

section E

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def Eps (C : Cv K Ω) (T : ThetaVarietyData K Ω) (a : T.M) (e : T.M → C.F) (β x₀ b : T.M) : C.F :=
  (T.ϑ (x₀ + a + β) / T.ϑ (x₀ + a + b)) • (e b * (e β)⁻¹)

end E

def EpsilonFunctionEquivariance : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ (a₀ a : T.M) (D₀ D : C.Dv) (e₀ e : T.M → C.F) (c₀ c : C.CurvePlace₂ → T.M → Ωˣ) (σ : Ω ≃ₐ[K] Ω),
    T.Gen h (k0 K k Ω) a₀ → (∀ z ∈ k0 K k Ω, σ z = z) → σ • a₀ - a ∈ T.Λ →
    Kvc C T π a₀ D₀ e₀ c₀ → Kvc C T π a D e c →
  ∀ (β x₀ : T.M), T.IsFixedOverSubfield (k0 K k Ω) β → T.IsFixedOverSubfield (k0 K k Ω) x₀ →
    (∀ (V : C.CurvePlace₂) (y : T.M), ¬ C.IsRationalPointOver (k0 K k Ω) V → π V = ZarhinThetaJacobians.cl T y → T.ϑ (y + β) ≠ 0) →
    (∀ b, T.IsFixedOverSubfield (k0 K k Ω) b →
      (∀ (V : C.CurvePlace₂) (y : T.M), ¬ C.IsRationalPointOver (k0 K k Ω) V → π V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b) ≠ 0) →
      (C.lift σ).σ (Eps C T a₀ e₀ β x₀ b) = Eps C T a e β x₀ b) ∧
    ∀ E₀ E : C.Dv, B.IsDivOf Ω C.F (e₀ β) E₀ → B.IsDivOf Ω C.F (e β) E → C.gs σ (D₀ + E₀) = D + E

def ThetaBasisAtGenericPoint : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C₁ T π₁ → Mor k C₂ T π₂ →
  ∀ U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂), Gd p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U →
  ∃ (a₀ : T.M) (D₀ : C₁.Dv × C₂.Dv) (e₀₁ : T.M → C₁.F) (e₀₂ : T.M → C₂.F) (c₀₁ : C₁.CurvePlace₂ → T.M → Ωˣ)
    (c₀₂ : C₂.CurvePlace₂ → T.M → Ωˣ) (β₁ β₂ x₀₁ x₀₂ : T.M)
    (R J n₀ : ℕ) (A : T.M) (b₁ b₂ : Fin R → T.M) (r₁ : Fin R → C₁.F) (r₂ : Fin R → C₂.F)
    (f : Fin J → Fin R → T.M → Ω),
    T.Gen h (k0 K k Ω) a₀ ∧ Kvc C₁ T π₁ a₀ D₀.1 e₀₁ c₀₁ ∧ Kvc C₂ T π₂ a₀ D₀.2 e₀₂ c₀₂ ∧
    T.IsFixedOverSubfield (k0 K k Ω) β₁ ∧ T.IsFixedOverSubfield (k0 K k Ω) β₂ ∧ T.IsFixedOverSubfield (k0 K k Ω) x₀₁ ∧ T.IsFixedOverSubfield (k0 K k Ω) x₀₂ ∧
    (∀ (V : C₁.CurvePlace₂) (y : T.M), ¬ C₁.IsRationalPointOver (k0 K k Ω) V → π₁ V = ZarhinThetaJacobians.cl T y → T.ϑ (y + β₁) ≠ 0) ∧
    (∀ (V : C₂.CurvePlace₂) (y : T.M), ¬ C₂.IsRationalPointOver (k0 K k Ω) V → π₂ V = ZarhinThetaJacobians.cl T y → T.ϑ (y + β₂) ≠ 0) ∧
    2 ≤ n₀ ∧ T.IsFixedOverSubfield (k0 K k Ω) A ∧ (∀ i, T.IsFixedOverSubfield (k0 K k Ω) (b₁ i) ∧ T.IsFixedOverSubfield (k0 K k Ω) (b₂ i)) ∧
    (∀ i, r₁ i ∈ C₁.FunctionSubfieldOver (k0 K k Ω) ∧ r₂ i ∈ C₂.FunctionSubfieldOver (k0 K k Ω)) ∧
    (∀ j i, f j i ∈ T.Sec (k0 K k Ω) n₀ (A - b₁ i - b₂ i)) ∧
    (∀ i (V : C₁.CurvePlace₂) (y : T.M), ¬ C₁.IsRationalPointOver (k0 K k Ω) V → π₁ V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b₁ i) ≠ 0) ∧
    (∀ i (V : C₂.CurvePlace₂) (y : T.M), ¬ C₂.IsRationalPointOver (k0 K k Ω) V → π₂ V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b₂ i) ≠ 0) ∧
    J = Module.finrank Ω (U a₀ D₀) ∧
    ∀ t ∈ U a₀ D₀, ((e₀₁ β₁)⁻¹ ⊗ₜ[Ω] (e₀₂ β₂)⁻¹) * t ∈ Submodule.span Ω (Set.range fun j : Fin J =>
      ∑ i, (f j i a₀ * T.ϑ (a₀ + x₀₁ + b₁ i) * T.ϑ (a₀ + x₀₂ + b₂ i)) •
        ((r₁ i * Eps C₁ T a₀ e₀₁ β₁ x₀₁ (b₁ i)) ⊗ₜ[Ω] (r₂ i * Eps C₂ T a₀ e₀₂ β₂ x₀₂ (b₂ i))))

end ThetaBasisStatements

end PadicSections.G.Mv
