import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierGenerators.NormalFormPower

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def IsGeneratorAtPoint {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω}
    (S : Sf T C₁ C₂) (h : ℕ) (L0 : IntermediateField K Ω) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂))
    (n : ℕ) (L : IntermediateField K Ω) (a : T.M) (Ψ : S.X → Ω) : Prop :=
  IsAlgClosedFiniteTrdeg L ∧ G2 C₁ C₂ L S.P₁ S.P₂ ∧ ∃ (D : C₁.Dv × C₂.Dv) (e₁ : T.M → C₁.F) (e₂ : T.M → C₂.F)
    (c₁ : C₁.CurvePlace₂ → T.M → Ωˣ) (c₂ : C₂.CurvePlace₂ → T.M → Ωˣ) (B : Fin n → T.M) (t : TensorFunctionField C₁ C₂),
    T.Gen h L0 a ∧ T.IsFixedOverSubfield L a ∧ (∀ j, T.IsFixedOverSubfield L (B j)) ∧ Kvc C₁ T S.π₁ a D.1 e₁ c₁ ∧
    Kvc C₂ T S.π₂ a D.2 e₂ c₂ ∧ (∀ b, T.IsFixedOverSubfield L b → e₁ b ∈ C₁.FunctionSubfieldOver L ∧ e₂ b ∈ C₂.FunctionSubfieldOver L) ∧
    t ∈ U a D ∧ t ∈ RationalTensorSubgroup C₁ C₂ L ∧ ∑ j, B j = n • S.b₀ - S.m • a ∧
    ∀ (x : S.X) (y₁ y₂ : T.M), ZarhinThetaJacobians.cl T y₁ = S.π₁ S.P₁ → ZarhinThetaJacobians.cl T y₂ = S.π₂ S.P₂ → y₁ + y₂ = S.m • S.rep x →
      Ψ x = S.ev t / ((c₁ S.P₁ y₁ : Ω) * (c₂ S.P₂ y₂ : Ω)) * T.ThetaTranslateProduct B (S.rep x) /
        T.ϑ (S.rep x + S.b₀) ^ n

theorem exists_isGeneratorAtPoint {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω}
    (S : Sf T C₁ C₂) (h : ℕ) (L0 : IntermediateField K Ω) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂))
    (n : ℕ) (L : IntermediateField K Ω) (Ψ : S.X → Ω) :
    S.IsGenericFamilyDatum h L0 U n L Ψ → ∃ a, IsGeneratorAtPoint S h L0 U n L a Ψ := by
  rintro ⟨h1, h2, a, D, e₁, e₂, c₁, c₂, B, t, hr⟩
  exact ⟨a, h1, h2, D, e₁, e₂, c₁, c₂, B, t, hr⟩

def GeneratorReducesToGenericMultiple : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  T8 T p h (k0 K k Ω) → ∀ n : ℕ, 1 ≤ n → ∀ (L : IntermediateField K Ω) (Ψ : S.X → Ω), S.IsGenericFamilyDatum h (k0 K k Ω) U (p * n) L Ψ →
    ∃ (a' : T.M) (κ : Ω) (Ψ₁ : S.X → Ω), κ ∈ L ∧ (∀ x, Ψ x = κ * Ψ₁ x) ∧ T.Gen h (k0 K k Ω) a' ∧
      T.IsFixedOverSubfield L a' ∧ IsGeneratorAtPoint S h (k0 K k Ω) U (p * n) L (p • a') Ψ₁

def GeneratorAtMultipleNormalForm : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  T8 T p h (k0 K k Ω) → ∀ n : ℕ, 1 ≤ n → ∀ (L : IntermediateField K Ω) (a' : T.M) (Ψ₁ : S.X → Ω), T.Gen h (k0 K k Ω) a' → T.IsFixedOverSubfield L a' →
    IsGeneratorAtPoint S h (k0 K k Ω) U (p * n) L (p • a') Ψ₁ →
    ∃ L₁ : IntermediateField K Ω, L ≤ L₁ ∧ IsAlgClosedFiniteTrdeg L₁ ∧ G2 C₁ C₂ L₁ S.P₁ S.P₂ ∧
      Ψ₁ ∈ Submodule.span L₁ {Ψ₂ | IsRefinedNormalFormGenerator (k := k) S p h U n L₁ Ψ₂}

def GeneratorValuesInCompositum : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  T8 T p h (k0 K k Ω) → ∀ n : ℕ, 1 ≤ n → ∀ (L : IntermediateField K Ω) (Ψ : S.X → Ω), S.IsGenericFamilyDatum h (k0 K k Ω) U (p * n) L Ψ →
    ∀ x, Ψ x ∈ L ⊔ S.E (k0 K k Ω) x

theorem generatorCombinationRefinedNormal_of_parts (ha : GeneratorReducesToGenericMultiple) (hb : GeneratorAtMultipleNormalForm) (hc : GeneratorValuesInCompositum) : GeneratorCombinationRefinedNormal := by
  intro p K k Ω _ _ _ _ _ _ _ hp hum h T hT C₁ C₂ S U hS hGd h8 n hn L Ψ hΨ
  obtain ⟨a', κ, Ψ₁, hκ, hΨκ, hgen, hfx, hGA⟩ := ha p K k Ω hp hum h T hT C₁ C₂ S U hS hGd h8 n hn L Ψ hΨ
  obtain ⟨L₁, hLL₁, hCl, hG2, hspan⟩ := hb p K k Ω hp hum h T hT C₁ C₂ S U hS hGd h8 n hn L a' Ψ₁ hgen hfx hGA
  refine ⟨L₁, hLL₁, hCl, hG2, ?_, hc p K k Ω hp hum h T hT C₁ C₂ S U hS hGd h8 n hn L Ψ hΨ⟩
  have : Ψ = (⟨κ, hLL₁ hκ⟩ : L₁) • Ψ₁ := by funext x; exact hΨκ x
  rw [this]
  exact Submodule.smul_mem _ _ hspan

end PadicSections.G.Mv
