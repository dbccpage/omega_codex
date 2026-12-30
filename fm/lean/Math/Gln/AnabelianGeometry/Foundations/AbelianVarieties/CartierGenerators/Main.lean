import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierGenerators.GeneratorAtPoint
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierGenerators.Part03
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierGenerators.Part04

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def IsStrongNormalFormGenerator {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω} (S : Sf T C₁ C₂) (p h : ℕ)
    (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)) (n : ℕ) (L₁ : IntermediateField K Ω) (Ψ : S.X → Ω) : Prop :=
  IsAlgClosedFiniteTrdeg L₁ ∧ G2 C₁ C₂ L₁ S.P₁ S.P₂ ∧
  ∃ (a a' : T.M) (D D' : C₁.Dv × C₂.Dv) (e₁ e₁' : T.M → C₁.F) (e₂ e₂' : T.M → C₂.F)
    (c₁ c₁' : C₁.CurvePlace₂ → T.M → Ωˣ) (c₂ c₂' : C₂.CurvePlace₂ → T.M → Ωˣ) (κ : Ω) (B : Fin (p * n) → T.M)
    (t t' : TensorFunctionField C₁ C₂) (b b' : T.M),
    p • a' = a ∧ T.Gen h (k0 K k Ω) a' ∧ T.IsFixedOverSubfield L₁ a' ∧
    Kvc C₁ T S.π₁ a D.1 e₁ c₁ ∧ Kvc C₂ T S.π₂ a D.2 e₂ c₂ ∧
    Kvc C₁ T S.π₁ a' D'.1 e₁' c₁' ∧ Kvc C₂ T S.π₂ a' D'.2 e₂' c₂' ∧
    (∀ y, T.IsFixedOverSubfield L₁ y → e₁ y ∈ C₁.FunctionSubfieldOver L₁ ∧ e₂ y ∈ C₂.FunctionSubfieldOver L₁ ∧ e₁' y ∈ C₁.FunctionSubfieldOver L₁ ∧ e₂' y ∈ C₂.FunctionSubfieldOver L₁) ∧
    t ∈ U a D ∧ t ∈ RationalTensorSubgroup C₁ C₂ (SectionRatioField₂ (k0 K k Ω) T a) ∧ t' ∈ U a (p • D') ∧ t' ∈ RationalTensorSubgroup C₁ C₂ L₁ ∧
    κ ∈ L₁ ∧ κ ≠ 0 ∧
    (∀ y₁ y₂ : T.M, ZarhinThetaJacobians.cl T y₁ = S.π₁ S.P₁ → ZarhinThetaJacobians.cl T y₂ = S.π₂ S.P₂ →
      S.ev t / ((c₁ S.P₁ y₁ : Ω) * (c₂ S.P₂ y₂ : Ω)) =
        κ * (S.ev t' / ((c₁' S.P₁ y₁ : Ω) * (c₂' S.P₂ y₂ : Ω)) ^ p)) ∧
    T.IsFixedOverSubfield (k0 K k Ω) b ∧ T.IsFixedOverSubfield (k0 K k Ω) b' ∧ e₁ b ∈ C₁.FunctionSubfieldOver (SectionRatioField₂ (k0 K k Ω) T a) ∧
    e₂ b' ∈ C₂.FunctionSubfieldOver (SectionRatioField₂ (k0 K k Ω) T a) ∧
    (∀ y, ZarhinThetaJacobians.cl T y = S.π₁ S.P₁ → T.ϑ (y + b) ≠ 0 ∧ T.ϑ (y + a + b) ≠ 0) ∧
    (∀ y, ZarhinThetaJacobians.cl T y = S.π₂ S.P₂ → T.ϑ (y + b') ≠ 0 ∧ T.ϑ (y + a + b') ≠ 0) ∧
    (∀ j, T.IsFixedOverSubfield L₁ (B j)) ∧ ∑ j, B j = (p * n) • S.b₀ - S.m • a ∧
    ∀ (x : S.X) (y₁ y₂ : T.M), ZarhinThetaJacobians.cl T y₁ = S.π₁ S.P₁ → ZarhinThetaJacobians.cl T y₂ = S.π₂ S.P₂ → y₁ + y₂ = S.m • S.rep x →
      Ψ x = S.ev t / ((c₁ S.P₁ y₁ : Ω) * (c₂ S.P₂ y₂ : Ω)) * T.ThetaTranslateProduct B (S.rep x) /
        T.ϑ (S.rep x + S.b₀) ^ (p * n)

def IsNormalizedGenerator {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω} (S : Sf T C₁ C₂) (p h : ℕ)
    (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)) (n : ℕ) (L : IntermediateField K Ω) (a' : T.M) (Ψ : S.X → Ω) : Prop :=
  IsAlgClosedFiniteTrdeg L ∧ G2 C₁ C₂ L S.P₁ S.P₂ ∧
  ∃ (D : C₁.Dv × C₂.Dv) (e₁ : T.M → C₁.F) (e₂ : T.M → C₂.F) (c₁ : C₁.CurvePlace₂ → T.M → Ωˣ)
    (c₂ : C₂.CurvePlace₂ → T.M → Ωˣ) (B : Fin (p * n) → T.M) (t : TensorFunctionField C₁ C₂) (b b' : T.M),
    T.Gen h (k0 K k Ω) a' ∧ T.IsFixedOverSubfield L a' ∧
    Kvc C₁ T S.π₁ (p • a') D.1 e₁ c₁ ∧ Kvc C₂ T S.π₂ (p • a') D.2 e₂ c₂ ∧
    (∀ y, T.IsFixedOverSubfield L y → e₁ y ∈ C₁.FunctionSubfieldOver L ∧ e₂ y ∈ C₂.FunctionSubfieldOver L) ∧
    t ∈ U (p • a') D ∧ t ∈ RationalTensorSubgroup C₁ C₂ (SectionRatioField₂ (k0 K k Ω) T (p • a')) ∧
    T.IsFixedOverSubfield (k0 K k Ω) b ∧ T.IsFixedOverSubfield (k0 K k Ω) b' ∧ e₁ b ∈ C₁.FunctionSubfieldOver (SectionRatioField₂ (k0 K k Ω) T (p • a')) ∧
    e₂ b' ∈ C₂.FunctionSubfieldOver (SectionRatioField₂ (k0 K k Ω) T (p • a')) ∧
    (∀ y, ZarhinThetaJacobians.cl T y = S.π₁ S.P₁ → T.ϑ (y + b) ≠ 0 ∧ T.ϑ (y + p • a' + b) ≠ 0) ∧
    (∀ y, ZarhinThetaJacobians.cl T y = S.π₂ S.P₂ → T.ϑ (y + b') ≠ 0 ∧ T.ϑ (y + p • a' + b') ≠ 0) ∧
    (∀ j, T.IsFixedOverSubfield L (B j)) ∧ ∑ j, B j = (p * n) • S.b₀ - S.m • (p • a') ∧
    ∀ (x : S.X) (y₁ y₂ : T.M), ZarhinThetaJacobians.cl T y₁ = S.π₁ S.P₁ → ZarhinThetaJacobians.cl T y₂ = S.π₂ S.P₂ → y₁ + y₂ = S.m • S.rep x →
      Ψ x = S.ev t / ((c₁ S.P₁ y₁ : Ω) * (c₂ S.P₂ y₂ : Ω)) * T.ThetaTranslateProduct B (S.rep x) /
        T.ϑ (S.rep x + S.b₀) ^ (p * n)

def StrongNormalFormInSpanDecomposed : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  T8 T p h (k0 K k Ω) → ∀ n : ℕ, 1 ≤ n → ∀ (L₁ L' : IntermediateField K Ω) (w : Fin n → T.M), IsGenericPointTuple (k := k) S p h U n L₁ L' w →
    ∀ Ψ : S.X → Ω, IsStrongNormalFormGenerator (k := k) S p h U n L₁ Ψ →
      Ψ ∈ Submodule.span L' {Ψ₁ | HasProductDecomposition (k := k) S p h U n L' Ψ₁}

def GeneratorCombinationOfNormalized : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  T8 T p h (k0 K k Ω) → ∀ n : ℕ, 1 ≤ n → ∀ (L : IntermediateField K Ω) (a' : T.M) (Ψ₁ : S.X → Ω), T.Gen h (k0 K k Ω) a' → T.IsFixedOverSubfield L a' →
    IsGeneratorAtPoint S h (k0 K k Ω) U (p * n) L (p • a') Ψ₁ →
    Ψ₁ ∈ Submodule.span L {Ψ₂ | IsNormalizedGenerator (k := k) S p h U n L a' Ψ₂}

def NormalizedIsStrongNormalForm : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  T8 T p h (k0 K k Ω) → ∀ n : ℕ, 1 ≤ n → ∀ (L : IntermediateField K Ω) (a' : T.M) (Ψ : S.X → Ω),
    IsNormalizedGenerator (k := k) S p h U n L a' Ψ → IsStrongNormalFormGenerator (k := k) S p h U n L Ψ

theorem generatorInSpanProductDecomposed_of_strongNormalForm (hPp : MultiplicationByIntegerProperty) (h0 : N0a) (hW : ExistsGenericPointTuple) (hb1 : GeneratorCombinationOfNormalized) (hb2 : NormalizedIsStrongNormalForm)
    (hC2 : StrongNormalFormInSpanDecomposed) : GeneratorInSpanProductDecomposed := by
  intro p K k Ω _ _ _ _ _ _ _ hp hum h T hT C₁ C₂ S U hS hGd h8 n hn L Ψ hΨ
  obtain ⟨a', κ, Ψ₁, hκ, hΨκ, hgen, hfx, hGA⟩ :=
    generatorReducesToGenericMultiple_holds hPp p K k Ω hp hum h T hT C₁ C₂ S U hS hGd h8 n hn L Ψ hΨ
  have hval := generatorValuesInCompositum_holds h0 p K k Ω hp hum h T hT C₁ C₂ S U hS hGd h8 n hn L Ψ hΨ
  have hCl : IsAlgClosedFiniteTrdeg L := hΨ.1
  have hG2 : G2 C₁ C₂ L S.P₁ S.P₂ := hΨ.2.1
  obtain ⟨L', w, hPw⟩ := hW p K k Ω hp hum h T hT C₁ C₂ S U hS n L hCl hG2
  refine ⟨L', hPw.2.2.1, hPw.1, hPw.2.1, ?_, hval⟩
  have h1 : Ψ₁ ∈ Submodule.span L {Ψ₂ | IsStrongNormalFormGenerator (k := k) S p h U n L Ψ₂} :=
    (Submodule.span_le.2 fun Ψ₂ hN => Submodule.subset_span
      (hb2 p K k Ω hp hum h T hT C₁ C₂ S U hS hGd h8 n hn L a' Ψ₂ hN))
      (hb1 p K k Ω hp hum h T hT C₁ C₂ S U hS hGd h8 n hn L a' Ψ₁ hgen hfx hGA)
  have h2 : Ψ₁ ∈ Submodule.span L' {Ψ₂ | IsStrongNormalFormGenerator (k := k) S p h U n L Ψ₂} := by
    obtain ⟨m, f, g, hsum⟩ := Submodule.mem_span_set'.1 h1
    rw [← hsum]
    refine Submodule.sum_mem _ fun j _ => ?_
    have : (f j • (g j : S.X → Ω)) = (⟨(f j : Ω), hPw.2.2.1 (f j).2⟩ : L') • (g j : S.X → Ω) := rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (g j).2)
  have h3 := (Submodule.span_le.2 fun Ψ₂ hN =>
    hC2 p K k Ω hp hum h T hT C₁ C₂ S U hS hGd h8 n hn L L' w hPw Ψ₂ hN) h2
  have : Ψ = (⟨κ, hPw.2.2.1 hκ⟩ : L') • Ψ₁ := by funext x; exact hΨκ x
  rw [this]
  exact Submodule.smul_mem _ _ h3

theorem cartierCoeffsDescendLevel_of_normalForm (h0 : N0a) (hCv : TensorSubspaceThirdProperty) (hPp : MultiplicationByIntegerProperty) (hA : RelationsSurviveProjection) (hB : SpecialGeneratorInSpanDescending) (hE : ProductsFreeOverCompositum)
    (hW : ExistsGenericPointTuple) (hb1 : GeneratorCombinationOfNormalized) (hb2 : NormalizedIsStrongNormalForm) (hC2 : StrongNormalFormInSpanDecomposed) : CartierCoeffsDescendLevel :=
  cartierCoeffsDescendLevel_of_generator h0 hCv (generatorInSpanDescending_of_productDecomposed hA hB hE (generatorInSpanProductDecomposed_of_strongNormalForm hPp h0 hW hb1 hb2 hC2) h0)

end PadicSections.G.Mv
