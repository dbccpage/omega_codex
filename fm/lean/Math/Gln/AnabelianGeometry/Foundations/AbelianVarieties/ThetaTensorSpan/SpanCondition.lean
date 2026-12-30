import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.TensorExpansion

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace SpanReferenceTransfer

section S

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω}

def SpanAt (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)) {R J : ℕ} (b₁ b₂ : Fin R → T.M)
    (r₁ : Fin R → C₁.F) (r₂ : Fin R → C₂.F) (f : Fin J → Fin R → T.M → Ω) (w : T.M → Ω)
    (L : IntermediateField K Ω) (a : T.M) (D : C₁.Dv × C₂.Dv) (e₁ : T.M → C₁.F) (e₂ : T.M → C₂.F) : Prop :=
  ∀ t ∈ U a D, t ∈ RationalTensorSubgroup C₁ C₂ L →
    ∃ c : Fin J → Ω, (∀ j, c j ∈ L) ∧
      w a • t = ∑ j, c j • ∑ i, f j i a • ((r₁ i * e₁ (b₁ i)) ⊗ₜ[Ω] (r₂ i * e₂ (b₂ i)))

end S

def Ref : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C₁ T π₁ → Mor k C₂ T π₂ →
  ∀ U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂), Gd p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U →
  ∃ (R J n₀ : ℕ) (A : T.M) (b₁ b₂ : Fin R → T.M) (r₁ : Fin R → C₁.F) (r₂ : Fin R → C₂.F)
    (f : Fin J → Fin R → T.M → Ω) (w : T.M → Ω),
    2 ≤ n₀ ∧ T.IsFixedOverSubfield (k0 K k Ω) A ∧ (∀ i, T.IsFixedOverSubfield (k0 K k Ω) (b₁ i) ∧ T.IsFixedOverSubfield (k0 K k Ω) (b₂ i)) ∧
    (∀ i, r₁ i ∈ C₁.FunctionSubfieldOver (k0 K k Ω) ∧ r₂ i ∈ C₂.FunctionSubfieldOver (k0 K k Ω)) ∧
    (∀ j i, f j i ∈ T.Sec (k0 K k Ω) n₀ (A - b₁ i - b₂ i)) ∧
    (∀ i (V : C₁.CurvePlace₂) (y : T.M), ¬ C₁.IsRationalPointOver (k0 K k Ω) V → π₁ V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b₁ i) ≠ 0) ∧
    (∀ i (V : C₂.CurvePlace₂) (y : T.M), ¬ C₂.IsRationalPointOver (k0 K k Ω) V → π₂ V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b₂ i) ≠ 0) ∧
    (∀ (L : IntermediateField K Ω) (a : T.M), IsAlgClosedFiniteTrdeg L → T.Gen h (k0 K k Ω) a → T.IsFixedOverSubfield L a → w a ∈ L ∧ w a ≠ 0) ∧
    (∀ (a : T.M) (D : C₁.Dv × C₂.Dv), T.Gen h (k0 K k Ω) a → K2 T π₁ π₂ a D → J ≤ Module.finrank Ω (U a D)) ∧
    ∀ (L : IntermediateField K Ω), IsAlgClosedFiniteTrdeg L → ∀ (a : T.M), T.Gen h (k0 K k Ω) a → T.IsFixedOverSubfield L a →
      (∃ (D : C₁.Dv × C₂.Dv) (e₁ : T.M → C₁.F) (e₂ : T.M → C₂.F) (c₁ : C₁.CurvePlace₂ → T.M → Ωˣ)
        (c₂ : C₂.CurvePlace₂ → T.M → Ωˣ), Kvc C₁ T π₁ a D.1 e₁ c₁ ∧ Kvc C₂ T π₂ a D.2 e₂ c₂ ∧ (∀ b, T.IsFixedOverSubfield L b → e₁ b ∈ C₁.FunctionSubfieldOver L ∧ e₂ b ∈ C₂.FunctionSubfieldOver L)) →
      ∃ (D : C₁.Dv × C₂.Dv) (e₁ : T.M → C₁.F) (e₂ : T.M → C₂.F) (c₁ : C₁.CurvePlace₂ → T.M → Ωˣ)
        (c₂ : C₂.CurvePlace₂ → T.M → Ωˣ), Kvc C₁ T π₁ a D.1 e₁ c₁ ∧ Kvc C₂ T π₂ a D.2 e₂ c₂ ∧ (∀ b, T.IsFixedOverSubfield L b → e₁ b ∈ C₁.FunctionSubfieldOver L ∧ e₂ b ∈ C₂.FunctionSubfieldOver L) ∧ SpanAt U b₁ b₂ r₁ r₂ f w L a D e₁ e₂

def Move : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C₁ T π₁ → Mor k C₂ T π₂ →
  ∀ U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂), Gd p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U →
  ∀ (R J n₀ : ℕ) (A : T.M) (b₁ b₂ : Fin R → T.M) (r₁ : Fin R → C₁.F) (r₂ : Fin R → C₂.F)
    (f : Fin J → Fin R → T.M → Ω) (w : T.M → Ω),
    2 ≤ n₀ ∧ T.IsFixedOverSubfield (k0 K k Ω) A ∧ (∀ i, T.IsFixedOverSubfield (k0 K k Ω) (b₁ i) ∧ T.IsFixedOverSubfield (k0 K k Ω) (b₂ i)) ∧
    (∀ i, r₁ i ∈ C₁.FunctionSubfieldOver (k0 K k Ω) ∧ r₂ i ∈ C₂.FunctionSubfieldOver (k0 K k Ω)) ∧
    (∀ j i, f j i ∈ T.Sec (k0 K k Ω) n₀ (A - b₁ i - b₂ i)) ∧
    (∀ i (V : C₁.CurvePlace₂) (y : T.M), ¬ C₁.IsRationalPointOver (k0 K k Ω) V → π₁ V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b₁ i) ≠ 0) ∧
    (∀ i (V : C₂.CurvePlace₂) (y : T.M), ¬ C₂.IsRationalPointOver (k0 K k Ω) V → π₂ V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b₂ i) ≠ 0) ∧
    (∀ (L : IntermediateField K Ω) (a : T.M), IsAlgClosedFiniteTrdeg L → T.Gen h (k0 K k Ω) a → T.IsFixedOverSubfield L a → w a ∈ L ∧ w a ≠ 0) ∧
    (∀ (a : T.M) (D : C₁.Dv × C₂.Dv), T.Gen h (k0 K k Ω) a → K2 T π₁ π₂ a D → J ≤ Module.finrank Ω (U a D)) →
    ∀ (L : IntermediateField K Ω), IsAlgClosedFiniteTrdeg L → ∀ (a : T.M), T.Gen h (k0 K k Ω) a → T.IsFixedOverSubfield L a →
    ∀ (D D' : C₁.Dv × C₂.Dv) (e₁ e₁' : T.M → C₁.F) (e₂ e₂' : T.M → C₂.F) (c₁ c₁' : C₁.CurvePlace₂ → T.M → Ωˣ)
      (c₂ c₂' : C₂.CurvePlace₂ → T.M → Ωˣ), Kvc C₁ T π₁ a D.1 e₁ c₁ ∧ Kvc C₂ T π₂ a D.2 e₂ c₂ ∧ (∀ b, T.IsFixedOverSubfield L b → e₁ b ∈ C₁.FunctionSubfieldOver L ∧ e₂ b ∈ C₂.FunctionSubfieldOver L) → Kvc C₁ T π₁ a D'.1 e₁' c₁' ∧ Kvc C₂ T π₂ a D'.2 e₂' c₂' ∧ (∀ b, T.IsFixedOverSubfield L b → e₁' b ∈ C₁.FunctionSubfieldOver L ∧ e₂' b ∈ C₂.FunctionSubfieldOver L) →
      SpanAt U b₁ b₂ r₁ r₂ f w L a D e₁ e₂ → SpanAt U b₁ b₂ r₁ r₂ f w L a D' e₁' e₂'

theorem thetaSectionEvaluation_of_move (hR : Ref) (hM : Move) : ThetaSectionEvaluation.TensorExpansion := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ hM1 hM2 Δ₁ Δ₂ π₁ π₂ hMo1 hMo2 U hG
  obtain ⟨R, J, n₀, A, b₁, b₂, r₁, r₂, f, w, h1, h2, h3, h4, h5, h6, h7, h8, h9, hsp⟩ :=
    hR p K k Ω hp hU h T hT C₁ C₂ hM1 hM2 Δ₁ Δ₂ π₁ π₂ hMo1 hMo2 U hG
  refine ⟨R, J, n₀, A, b₁, b₂, r₁, r₂, f, w, h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_⟩
  intro L hL a D e₁ e₂ c₁ c₂ hGen hFa hK1 hK2 he t ht htL
  obtain ⟨D₀, f₁, f₂, d₁, d₂, hk1, hk2, hf, hS⟩ :=
    hsp L hL a hGen hFa ⟨D, e₁, e₂, c₁, c₂, hK1, hK2, he⟩
  exact hM p K k Ω hp hU h T hT C₁ C₂ hM1 hM2 Δ₁ Δ₂ π₁ π₂ hMo1 hMo2 U hG R J n₀ A b₁ b₂ r₁ r₂ f w ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    L hL a hGen hFa D₀ D f₁ e₁ f₂ e₂ d₁ c₁ d₂ c₂ ⟨hk1, hk2, hf⟩ ⟨hK1, hK2, he⟩ hS t ht htL

end SpanReferenceTransfer

end PadicSections.G.Mv
