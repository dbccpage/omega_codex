import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part09

noncomputable section

open Classical

namespace PadicSections.G.CartierProductFamilyReduction

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def F : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  T8 T p h (k0 K k Ω) → TorsionZeroCountBound T p h (k0 K k Ω) →
  ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C₁ T π₁ → Mor k C₂ T π₂ →
  ∀ (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), Fam p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U → ∀ c : ℕ,
    Fam p h (k0 K k Ω) Δ₁ Δ₂ T (fun V => p ^ c • π₁ V) (fun V => p ^ c • π₂ V) (fun a D => U (p ^ c • a) D ⊓ Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ D))

def M : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  T8 T p h (k0 K k Ω) → TorsionZeroCountBound T p h (k0 K k Ω) →
  ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C₁ T π₁ → Mor k C₂ T π₂ →
  ∀ (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), Fam p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U →
  (∃ (a : T.M) (D : C₁.Dv × C₂.Dv), T.Gen h (k0 K k Ω) a ∧ K2 T π₁ π₂ a D ∧ ¬ DichotomyFirstCase p Δ₁ Δ₂ T U a D) →
  ∃ c₀ : ℕ, ∀ c ≥ c₀, ∀ a : T.M, T.Gen h (k0 K k Ω) a →
    ∀ D : C₁.Dv × C₂.Dv, K2 T (fun V => p ^ c • π₁ V) (fun V => p ^ c • π₂ V) a D →
      (fun a D => U (p ^ c • a) D ⊓ Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ D)) a D ≠ ⊥ ∧ ((fun a D => U (p ^ c • a) D ⊓ Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ D)) a D : Set (TensorFunctionField C₁ C₂)) ⊆ StableTensorDifferentials p Δ₁ Δ₂ D ∧
      ∀ t ∈ (fun a D => U (p ^ c • a) D ⊓ Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ D)) a D, ∃ t' ∈ (fun a D => U (p ^ c • a) D ⊓ Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ D)) (p • a) (p • D), C2 p Δ₁ Δ₂ t' = t

def Q : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  T8 T p h (k0 K k Ω) → TorsionZeroCountBound T p h (k0 K k Ω) →
  ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C₁ T π₁ → Mor k C₂ T π₂ →
  ∀ (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), Fam p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U →
  ∃ c₁ : ℕ, ∀ c ≥ c₁, ∀ a : T.M, T.Gen h (k0 K k Ω) a →
    ∃ D : C₁.Dv × C₂.Dv, K2 T (fun V => p ^ c • π₁ V) (fun V => p ^ c • π₂ V) a D ∧
      D.1 ∈ RationallySpannedDivisors C₁ (SectionRatioField₂ (k0 K k Ω) T a) ∧ D.2 ∈ RationallySpannedDivisors C₂ (SectionRatioField₂ (k0 K k Ω) T a) ∧
      (fun a D => U (p ^ c • a) D ⊓ Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ D)) a D = Submodule.span Ω (((fun a D => U (p ^ c • a) D ⊓ Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ D)) a D : Set (TensorFunctionField C₁ C₂)) ∩
        AddSubgroup.closure {t | ∃ f ∈ C₁.FunctionSubfieldOver (SectionRatioField₂ (k0 K k Ω) T a), ∃ f' ∈ C₂.FunctionSubfieldOver (SectionRatioField₂ (k0 K k Ω) T a),
          t = f ⊗ₜ[Ω] f'})

theorem glue (hF : F) (hM : M) (hQ : Q) : TensorDifferentialAuxiliaryC := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm h T hT h8 hz C₁ C₂ h1 h2 Δ₁ Δ₂ π₁ π₂ hm1 hm2 U hU hN
  obtain ⟨c₀, hc₀⟩ := hM p K k Ω hp hUm h T hT h8 hz C₁ C₂ h1 h2 Δ₁ Δ₂ π₁ π₂ hm1 hm2 U hU hN
  obtain ⟨c₁, hc₁⟩ := hQ p K k Ω hp hUm h T hT h8 hz C₁ C₂ h1 h2 Δ₁ Δ₂ π₁ π₂ hm1 hm2 U hU
  refine ⟨max c₀ c₁, hF p K k Ω hp hUm h T hT h8 hz C₁ C₂ h1 h2 Δ₁ Δ₂ π₁ π₂ hm1 hm2 U hU _,
    fun a ha => ⟨fun D hD => hc₀ _ (le_max_left _ _) a ha D hD, hc₁ _ (le_max_right _ _) a ha⟩⟩

end PadicSections.G.CartierProductFamilyReduction
