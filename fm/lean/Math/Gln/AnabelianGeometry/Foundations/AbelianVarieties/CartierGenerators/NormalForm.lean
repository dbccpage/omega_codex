import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierGenerators.GeneratorReduction

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def IsNormalFormGenerator {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω} (S : Sf T C₁ C₂) (p h : ℕ)
    (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)) (n : ℕ) (L₁ : IntermediateField K Ω) (Ψ : S.X → Ω) : Prop :=
  IsAlgClosedFiniteTrdeg L₁ ∧ G2 C₁ C₂ L₁ S.P₁ S.P₂ ∧
  ∃ (a a' : T.M) (D D' : C₁.Dv × C₂.Dv) (e₁ e₁' : T.M → C₁.F) (e₂ e₂' : T.M → C₂.F)
    (c₁ c₁' : C₁.CurvePlace₂ → T.M → Ωˣ) (c₂ c₂' : C₂.CurvePlace₂ → T.M → Ωˣ) (κ₁ κ₂ : Ω) (B : Fin (p * n) → T.M)
    (t : TensorFunctionField C₁ C₂) (b b' : T.M),
    p • a' = a ∧ T.Gen h (k0 K k Ω) a' ∧ T.IsFixedOverSubfield L₁ a' ∧ D = p • D' ∧
    Kvc C₁ T S.π₁ a D.1 e₁ c₁ ∧ Kvc C₂ T S.π₂ a D.2 e₂ c₂ ∧
    Kvc C₁ T S.π₁ a' D'.1 e₁' c₁' ∧ Kvc C₂ T S.π₂ a' D'.2 e₂' c₂' ∧
    (∀ y, T.IsFixedOverSubfield L₁ y → e₁ y ∈ C₁.FunctionSubfieldOver L₁ ∧ e₂ y ∈ C₂.FunctionSubfieldOver L₁ ∧ e₁' y ∈ C₁.FunctionSubfieldOver L₁ ∧ e₂' y ∈ C₂.FunctionSubfieldOver L₁) ∧
    κ₁ ∈ L₁ ∧ κ₂ ∈ L₁ ∧ (∀ V y, (c₁ V y : Ω) = κ₁ * (c₁' V y : Ω) ^ p) ∧
    (∀ V y, (c₂ V y : Ω) = κ₂ * (c₂' V y : Ω) ^ p) ∧
    t ∈ U a D ∧ t ∈ RationalTensorSubgroup C₁ C₂ (SectionRatioField₂ (k0 K k Ω) T a) ∧
    T.IsFixedOverSubfield (k0 K k Ω) b ∧ T.IsFixedOverSubfield (k0 K k Ω) b' ∧ e₁ b ∈ C₁.FunctionSubfieldOver (SectionRatioField₂ (k0 K k Ω) T a) ∧
    e₂ b' ∈ C₂.FunctionSubfieldOver (SectionRatioField₂ (k0 K k Ω) T a) ∧
    (∀ y, ZarhinThetaJacobians.cl T y = S.π₁ S.P₁ → T.ϑ (y + b) ≠ 0 ∧ T.ϑ (y + a + b) ≠ 0) ∧
    (∀ y, ZarhinThetaJacobians.cl T y = S.π₂ S.P₂ → T.ϑ (y + b') ≠ 0 ∧ T.ϑ (y + a + b') ≠ 0) ∧
    (∀ j, T.IsFixedOverSubfield L₁ (B j)) ∧ ∑ j, B j = (p * n) • S.b₀ - S.m • a ∧
    ∀ (x : S.X) (y₁ y₂ : T.M), ZarhinThetaJacobians.cl T y₁ = S.π₁ S.P₁ → ZarhinThetaJacobians.cl T y₂ = S.π₂ S.P₂ → y₁ + y₂ = S.m • S.rep x →
      Ψ x = S.ev t / ((c₁ S.P₁ y₁ : Ω) * (c₂ S.P₂ y₂ : Ω)) * T.ThetaTranslateProduct B (S.rep x) /
        T.ϑ (S.rep x + S.b₀) ^ (p * n)

def IsGenericPointTuple {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω} (S : Sf T C₁ C₂) (p h : ℕ)
    (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)) (n : ℕ) (L₁ L' : IntermediateField K Ω) (w : Fin n → T.M) : Prop :=
  IsAlgClosedFiniteTrdeg L' ∧ G2 C₁ C₂ L' S.P₁ S.P₂ ∧ L₁ ≤ L' ∧ (∀ j, T.IsFixedOverSubfield L' (w j)) ∧
    ∀ j : Fin n, j.val ≠ 0 → ∃ Lj : IntermediateField K Ω, IsAlgClosedFiniteTrdeg Lj ∧ L₁ ≤ Lj ∧ S.E₀ (k0 K k Ω) ≤ Lj ∧
      (∀ i : Fin n, i.val ≠ 0 → i < j → T.IsFixedOverSubfield Lj (w i)) ∧ T.Gen h Lj (w j)

def ExistsGenericPointTuple : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
  ∀ (n : ℕ) (L₁ : IntermediateField K Ω), IsAlgClosedFiniteTrdeg L₁ → G2 C₁ C₂ L₁ S.P₁ S.P₂ →
    ∃ (L' : IntermediateField K Ω) (w : Fin n → T.M), IsGenericPointTuple (k := k) S p h U n L₁ L' w

def GeneratorCombinationOfNormalForms : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  T8 T p h (k0 K k Ω) → ∀ n : ℕ, 1 ≤ n → ∀ (L : IntermediateField K Ω) (Ψ : S.X → Ω), S.IsGenericFamilyDatum h (k0 K k Ω) U (p * n) L Ψ →
    ∃ L₁ : IntermediateField K Ω, L ≤ L₁ ∧ IsAlgClosedFiniteTrdeg L₁ ∧ G2 C₁ C₂ L₁ S.P₁ S.P₂ ∧
      Ψ ∈ Submodule.span L₁ {Ψ₁ | IsNormalFormGenerator (k := k) S p h U n L₁ Ψ₁} ∧
      ∀ x, Ψ x ∈ L ⊔ S.E (k0 K k Ω) x

def NormalFormInSpanDecomposed : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  T8 T p h (k0 K k Ω) → ∀ n : ℕ, 1 ≤ n → ∀ (L₁ L' : IntermediateField K Ω) (w : Fin n → T.M), IsGenericPointTuple (k := k) S p h U n L₁ L' w →
    ∀ Ψ : S.X → Ω, IsNormalFormGenerator (k := k) S p h U n L₁ Ψ →
      Ψ ∈ Submodule.span L' {Ψ₁ | HasProductDecomposition (k := k) S p h U n L' Ψ₁}

theorem generatorInSpanProductDecomposed_of_normalForms (hW : ExistsGenericPointTuple) (hC1 : GeneratorCombinationOfNormalForms) (hC2 : NormalFormInSpanDecomposed) : GeneratorInSpanProductDecomposed := by
  intro p K k Ω _ _ _ _ _ _ _ hp hum h T hT C₁ C₂ S U hS hGd h8 n hn L Ψ hΨ
  obtain ⟨L₁, hLL₁, hCl₁, hG₁, hspan, hval⟩ := hC1 p K k Ω hp hum h T hT C₁ C₂ S U hS hGd h8 n hn L Ψ hΨ
  obtain ⟨L', w, hPw⟩ := hW p K k Ω hp hum h T hT C₁ C₂ S U hS n L₁ hCl₁ hG₁
  refine ⟨L', hLL₁.trans hPw.2.2.1, hPw.1, hPw.2.1, ?_, hval⟩
  have h1 : Ψ ∈ Submodule.span L' {Ψ₁ | IsNormalFormGenerator (k := k) S p h U n L₁ Ψ₁} := by
    obtain ⟨m, f, g, hsum⟩ := Submodule.mem_span_set'.1 hspan
    rw [← hsum]
    refine Submodule.sum_mem _ fun j _ => ?_
    have : (f j • (g j : S.X → Ω)) = (⟨(f j : Ω), hPw.2.2.1 (f j).2⟩ : L') • (g j : S.X → Ω) := rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (g j).2)
  exact (Submodule.span_le.2 fun Ψ₁ hN =>
    hC2 p K k Ω hp hum h T hT C₁ C₂ S U hS hGd h8 n hn L₁ L' w hPw Ψ₁ hN) h1

end PadicSections.G.Mv
