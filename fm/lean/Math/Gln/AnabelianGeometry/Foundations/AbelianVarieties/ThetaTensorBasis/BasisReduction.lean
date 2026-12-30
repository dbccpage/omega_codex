import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaTensorBasis.EpsilonFunction

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ThetaBasisCount

section D

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {h : ℕ} {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω} {Δ₁ : CoordinateDerivation₂ C₁} {Δ₂ : CoordinateDerivation₂ C₂}
  {π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} {π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T}

def DataAt (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (h : ℕ) (T : ThetaVarietyData K Ω) (C₁ C₂ : Cv K Ω) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂))
    (a₀ : T.M) (D₀ : C₁.Dv × C₂.Dv) (e₀₁ : T.M → C₁.F) (e₀₂ : T.M → C₂.F) (c₀₁ : C₁.CurvePlace₂ → T.M → Ωˣ)
    (c₀₂ : C₂.CurvePlace₂ → T.M → Ωˣ) (β₁ β₂ x₀₁ x₀₂ : T.M)
    (R J n₀ : ℕ) (A : T.M) (b₁ b₂ : Fin R → T.M) (r₁ : Fin R → C₁.F) (r₂ : Fin R → C₂.F)
    (f : Fin J → Fin R → T.M → Ω) : Prop :=
    T.Gen h (k0 K k Ω) a₀ ∧ Kvc C₁ T π₁ a₀ D₀.1 e₀₁ c₀₁ ∧ Kvc C₂ T π₂ a₀ D₀.2 e₀₂ c₀₂ ∧
    T.IsFixedOverSubfield (k0 K k Ω) β₁ ∧ T.IsFixedOverSubfield (k0 K k Ω) β₂ ∧ T.IsFixedOverSubfield (k0 K k Ω) x₀₁ ∧ T.IsFixedOverSubfield (k0 K k Ω) x₀₂ ∧
    (∀ (V : C₁.CurvePlace₂) (y : T.M), ¬ C₁.IsRationalPointOver (k0 K k Ω) V → π₁ V = ZarhinThetaJacobians.cl T y → T.ϑ (y + β₁) ≠ 0) ∧
    (∀ (V : C₂.CurvePlace₂) (y : T.M), ¬ C₂.IsRationalPointOver (k0 K k Ω) V → π₂ V = ZarhinThetaJacobians.cl T y → T.ϑ (y + β₂) ≠ 0) ∧
    (∃ (V : C₁.CurvePlace₂) (y : T.M), C₁.IsRationalPointOver (k0 K k Ω) V ∧ π₁ V = ZarhinThetaJacobians.cl T y ∧ T.IsFixedOverSubfield (k0 K k Ω) y ∧ T.ϑ (y + β₁) ≠ 0) ∧
    (∃ (V : C₂.CurvePlace₂) (y : T.M), C₂.IsRationalPointOver (k0 K k Ω) V ∧ π₂ V = ZarhinThetaJacobians.cl T y ∧ T.IsFixedOverSubfield (k0 K k Ω) y ∧ T.ϑ (y + β₂) ≠ 0) ∧
    2 ≤ n₀ ∧ T.IsFixedOverSubfield (k0 K k Ω) A ∧ (∀ i, T.IsFixedOverSubfield (k0 K k Ω) (b₁ i) ∧ T.IsFixedOverSubfield (k0 K k Ω) (b₂ i)) ∧
    (∀ i, r₁ i ∈ C₁.FunctionSubfieldOver (k0 K k Ω) ∧ r₂ i ∈ C₂.FunctionSubfieldOver (k0 K k Ω)) ∧
    (∀ j i, f j i ∈ T.Sec (k0 K k Ω) n₀ (A - b₁ i - b₂ i)) ∧
    (∀ i (V : C₁.CurvePlace₂) (y : T.M), ¬ C₁.IsRationalPointOver (k0 K k Ω) V → π₁ V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b₁ i) ≠ 0) ∧
    (∀ i (V : C₂.CurvePlace₂) (y : T.M), ¬ C₂.IsRationalPointOver (k0 K k Ω) V → π₂ V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b₂ i) ≠ 0) ∧
    J = Module.finrank Ω (U a₀ D₀) ∧
    ∀ t ∈ U a₀ D₀, ((e₀₁ β₁)⁻¹ ⊗ₜ[Ω] (e₀₂ β₂)⁻¹) * t ∈ Submodule.span Ω (Set.range fun j : Fin J =>
      ∑ i, (f j i a₀ * T.ϑ (a₀ + x₀₁ + b₁ i) * T.ϑ (a₀ + x₀₂ + b₂ i)) •
        ((r₁ i * ThetaBasisStatements.Eps C₁ T a₀ e₀₁ β₁ x₀₁ (b₁ i)) ⊗ₜ[Ω] (r₂ i * ThetaBasisStatements.Eps C₂ T a₀ e₀₂ β₂ x₀₂ (b₂ i))))

end D

def ThetaBasisWithRationalPlaces : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C₁ T π₁ → Mor k C₂ T π₂ →
  ∀ U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂), Gd p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U →
  ∃ (a₀ : T.M) (D₀ : C₁.Dv × C₂.Dv) (e₀₁ : T.M → C₁.F) (e₀₂ : T.M → C₂.F) (c₀₁ : C₁.CurvePlace₂ → T.M → Ωˣ)
    (c₀₂ : C₂.CurvePlace₂ → T.M → Ωˣ) (β₁ β₂ x₀₁ x₀₂ : T.M)
    (R J n₀ : ℕ) (A : T.M) (b₁ b₂ : Fin R → T.M) (r₁ : Fin R → C₁.F) (r₂ : Fin R → C₂.F)
    (f : Fin J → Fin R → T.M → Ω), DataAt K k Ω h T C₁ C₂ π₁ π₂ U a₀ D₀ e₀₁ e₀₂ c₀₁ c₀₂ β₁ β₂ x₀₁ x₀₂ R J n₀ A b₁ b₂ r₁ r₂ f

def Tr : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C₁ T π₁ → Mor k C₂ T π₂ →
  ∀ U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂), Gd p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U →
  ∀ (a₀ : T.M) (D₀ : C₁.Dv × C₂.Dv) (e₀₁ : T.M → C₁.F) (e₀₂ : T.M → C₂.F) (c₀₁ : C₁.CurvePlace₂ → T.M → Ωˣ)
    (c₀₂ : C₂.CurvePlace₂ → T.M → Ωˣ) (β₁ β₂ x₀₁ x₀₂ : T.M)
    (R J n₀ : ℕ) (A : T.M) (b₁ b₂ : Fin R → T.M) (r₁ : Fin R → C₁.F) (r₂ : Fin R → C₂.F)
    (f : Fin J → Fin R → T.M → Ω), DataAt K k Ω h T C₁ C₂ π₁ π₂ U a₀ D₀ e₀₁ e₀₂ c₀₁ c₀₂ β₁ β₂ x₀₁ x₀₂ R J n₀ A b₁ b₂ r₁ r₂ f →
    ∀ (a : T.M) (D : C₁.Dv × C₂.Dv) (e₁ : T.M → C₁.F) (e₂ : T.M → C₂.F) (c₁ : C₁.CurvePlace₂ → T.M → Ωˣ)
      (c₂ : C₂.CurvePlace₂ → T.M → Ωˣ), T.Gen h (k0 K k Ω) a → Kvc C₁ T π₁ a D.1 e₁ c₁ → Kvc C₂ T π₂ a D.2 e₂ c₂ →
      ∀ t ∈ U a D, t ∈ Submodule.span Ω (Set.range fun j : Fin J =>
        ∑ i, f j i a • ((r₁ i * e₁ (b₁ i)) ⊗ₜ[Ω] (r₂ i * e₂ (b₂ i))))

def Cnt : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C₁ T π₁ → Mor k C₂ T π₂ →
  ∀ U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂), Gd p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U →
  ∀ (a₀ : T.M) (D₀ : C₁.Dv × C₂.Dv) (e₀₁ : T.M → C₁.F) (e₀₂ : T.M → C₂.F) (c₀₁ : C₁.CurvePlace₂ → T.M → Ωˣ)
    (c₀₂ : C₂.CurvePlace₂ → T.M → Ωˣ) (β₁ β₂ x₀₁ x₀₂ : T.M)
    (R J n₀ : ℕ) (A : T.M) (b₁ b₂ : Fin R → T.M) (r₁ : Fin R → C₁.F) (r₂ : Fin R → C₂.F)
    (f : Fin J → Fin R → T.M → Ω), DataAt K k Ω h T C₁ C₂ π₁ π₂ U a₀ D₀ e₀₁ e₀₂ c₀₁ c₀₂ β₁ β₂ x₀₁ x₀₂ R J n₀ A b₁ b₂ r₁ r₂ f →
    ∀ (a : T.M) (D : C₁.Dv × C₂.Dv), T.Gen h (k0 K k Ω) a → K2 T π₁ π₂ a D →
      Module.finrank Ω (U a₀ D₀) ≤ Module.finrank Ω (U a D)

theorem bas_of (hB : ThetaBasisWithRationalPlaces) (hT : Tr) (hC : Cnt) : ReferenceSpanOfBasis.Bas := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT' C₁ C₂ hM1 hM2 Δ₁ Δ₂ π₁ π₂ hMo1 hMo2 U hG
  obtain ⟨a₀, D₀, e₀₁, e₀₂, c₀₁, c₀₂, β₁, β₂, x₀₁, x₀₂, R, J, n₀, A, b₁, b₂, r₁, r₂, f, hd⟩ := hB p K k Ω hp hU h T hT' C₁ C₂ hM1 hM2 Δ₁ Δ₂ π₁ π₂ hMo1 hMo2 U hG
  have hd' := hd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h1, h2, h3, h4, h5, h6, h7, hJ, -⟩ := hd'
  refine ⟨R, J, n₀, A, b₁, b₂, r₁, r₂, f, fun _ => 1, h1, h2, h3, h4, h5, h6, h7,
    fun L a _ _ _ => ⟨one_mem L, one_ne_zero⟩, ?_, ?_⟩
  · intro a D hGa hK
    rw [hJ]
    exact hC p K k Ω hp hU h T hT' C₁ C₂ hM1 hM2 Δ₁ Δ₂ π₁ π₂ hMo1 hMo2 U hG a₀ D₀ e₀₁ e₀₂ c₀₁ c₀₂ β₁ β₂ x₀₁ x₀₂ R J n₀ A b₁ b₂ r₁ r₂ f hd a D hGa hK
  · intro a D e₁ e₂ c₁ c₂ hGa hk1 hk2 t ht
    rw [one_smul]
    exact hT p K k Ω hp hU h T hT' C₁ C₂ hM1 hM2 Δ₁ Δ₂ π₁ π₂ hMo1 hMo2 U hG a₀ D₀ e₀₁ e₀₂ c₀₁ c₀₂ β₁ β₂ x₀₁ x₀₂ R J n₀ A b₁ b₂ r₁ r₂ f hd a D e₁ e₂ c₁ c₂
      hGa hk1 hk2 t ht

end ThetaBasisCount

end PadicSections.G.Mv
