import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.QuadraticSectionValues.Components

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace GeneratorDescentComponents

def RationalGeneratorProperty : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C : Cv K Ω) (S : Sf T C C) (U : T.M → C.Dv × C.Dv → Submodule Ω (TensorFunctionField C C)),
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → S.m = 1 → T.ϑ S.b₀ ≠ 0 →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  ∀ ks : C.F → Ω, (∀ q ∈ B.LSp (2 • S.Δ₁.K₀), ∀ q' ∈ B.LSp (2 • S.Δ₁.K₀), ks (q + q') = ks q + ks q') →
    (∀ (c : Ω), ∀ q ∈ B.LSp (2 • S.Δ₁.K₀), ks (c • q) = c * ks q) →
    (∀ q ∈ B.LSp (2 • S.Δ₁.K₀), q ∈ C.FunctionSubfieldOver (k0 K k Ω) → ks q ∈ k0 K k Ω) →
    (∀ (a : T.M) (D : C.Dv), T.Gen h (k0 K k Ω) a → HasThetaPullbackDatum C T S.π₁ a D →
      ∀ t ∈ U a (D, -D), ks (LinearMap.mul' Ω C.F t) = 0) →
  ∀ n : ℕ, 1 ≤ n → ∀ (L : IntermediateField K Ω) (Ψ : S.X → Ω), S.IsGenericFamilyDatum h (k0 K k Ω) U n L Ψ →
    SpecializationVanishing.IsQuadraticSectionValue C L S.Δ₁.K₀ S.P₁ S.P₂ ks Ψ

def Spl : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C : Cv K Ω) (S : Sf T C C) (U : T.M → C.Dv × C.Dv → Submodule Ω (TensorFunctionField C C)),
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → S.m = 1 → T.ϑ S.b₀ ≠ 0 →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  ∀ ks : C.F → Ω, (∀ q ∈ B.LSp (2 • S.Δ₁.K₀), ∀ q' ∈ B.LSp (2 • S.Δ₁.K₀), ks (q + q') = ks q + ks q') →
    (∀ (c : Ω), ∀ q ∈ B.LSp (2 • S.Δ₁.K₀), ks (c • q) = c * ks q) →
    (∀ q ∈ B.LSp (2 • S.Δ₁.K₀), q ∈ C.FunctionSubfieldOver (k0 K k Ω) → ks q ∈ k0 K k Ω) →
    (∀ (a : T.M) (D : C.Dv), T.Gen h (k0 K k Ω) a → HasThetaPullbackDatum C T S.π₁ a D →
      ∀ t ∈ U a (D, -D), ks (LinearMap.mul' Ω C.F t) = 0) →
  ∀ n : ℕ, 1 ≤ n → ∀ (L : IntermediateField K Ω) (Ψ : S.X → Ω), S.IsGenericFamilyDatum h (k0 K k Ω) U n L Ψ →
    SpecializationVanishing.IsQuadraticSectionValue C L S.Δ₁.K₀ S.P₁ S.P₂ ks Ψ →
    ∀ (r : ℕ) (b : Fin r → Ω) (ψ : Fin r → S.X → Ω), (∀ l, b l ∈ L) → LinearIndependent (k0 K k Ω) b →
      (∀ l, ψ l ∈ S.NN h (k0 K k Ω) U n) → Ψ = (fun x => ∑ l, b l * ψ l x) →
      ∀ l, SpecializationVanishing.IsQuadraticSectionValue C (k0 K k Ω) S.Δ₁.K₀ S.P₁ S.P₂ ks (ψ l)

theorem componentProperty_of_generator_of_split (hG : RationalGeneratorProperty) (hS : Spl) : ComponentProperty.CompP := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C S U hΔ hπ hOK hm hϑ hGd ks hka hks hkk hk0 n hn L Ψ hΨ
  exact hS p K k Ω hp hU h T hT C S U hΔ hπ hOK hm hϑ hGd ks hka hks hkk hk0 n hn L Ψ hΨ
    (hG p K k Ω hp hU h T hT C S U hΔ hπ hOK hm hϑ hGd ks hka hks hkk hk0 n hn L Ψ hΨ)

end GeneratorDescentComponents

theorem nk_of_n0a_genL_spl (hN0a : N0a) (hG : GeneratorDescentComponents.RationalGeneratorProperty) (hS : GeneratorDescentComponents.Spl) : CurveJacobianStatementB :=
  quadraticSectionValues_of_componentProperty hN0a (GeneratorDescentComponents.componentProperty_of_generator_of_split hG hS)

end PadicSections.G.Mv
