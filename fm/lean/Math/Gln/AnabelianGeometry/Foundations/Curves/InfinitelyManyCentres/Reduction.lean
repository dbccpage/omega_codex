import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part12

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def DiagonalCentreAtTorsionPoint : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (s₀ : Sp Ω), S.SpecializesIntoBaseField (k0 K k Ω) x s₀ →
    ¬ {V : C.CurvePlace₂ × C.CurvePlace₂ | ∃ s : Sp Ω, S.SpecializationExtends (k0 K k Ω) x s s₀ ∧ PlaceSpecializesTo C (k0 K k Ω) s S.P₁ V.1 ∧ PlaceSpecializesTo C (k0 K k Ω) s S.P₂ V.2}.Finite →
    ∃ x₀ ∈ T.TorsionPreimageSubgroup S.m, ∀ s : Sp Ω, S.SpecializationExtends (k0 K k Ω) x s s₀ → ∃ V : C.CurvePlace₂, S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀

def DiagonalCentrePointsLieAbove : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (s₀ : Sp Ω), S.SpecializesIntoBaseField (k0 K k Ω) x s₀ →
    ¬ {V : C.CurvePlace₂ × C.CurvePlace₂ | ∃ s : Sp Ω, S.SpecializationExtends (k0 K k Ω) x s s₀ ∧ PlaceSpecializesTo C (k0 K k Ω) s S.P₁ V.1 ∧ PlaceSpecializesTo C (k0 K k Ω) s S.P₂ V.2}.Finite →
  ∀ x₀ ∈ T.TorsionPreimageSubgroup S.m, (∀ s : Sp Ω, S.SpecializationExtends (k0 K k Ω) x s s₀ → ∃ V : C.CurvePlace₂, S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀) →
    ∀ (s : Sp Ω) (V : C.CurvePlace₂), S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀ → S.SpecializationExtends (k0 K k Ω) x s s₀

theorem diagonalCentreAbove_glue (hF : DiagonalCentreAtTorsionPoint) (hB : DiagonalCentrePointsLieAbove) : Mv.D0b := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hJ C hC hNH S hΔ hπ hS' hO hFi x s₀ hP
  by_cases hfin : {V : C.CurvePlace₂ × C.CurvePlace₂ | ∃ s : Sp Ω, S.SpecializationExtends (k0 K k Ω) x s s₀ ∧ PlaceSpecializesTo C (k0 K k Ω) s S.P₁ V.1 ∧ PlaceSpecializesTo C (k0 K k Ω) s S.P₂ V.2}.Finite
  · exact Or.inl hfin
  · right
    obtain ⟨x₀, hx₀, hfw⟩ := hF p K k Ω hp hU h T hT hJ C hC hNH S hΔ hπ hS' hO hFi x s₀ hP hfin
    refine ⟨x₀, hx₀, fun s => ⟨hfw s, fun ⟨V, hA⟩ => ?_⟩⟩
    exact hB p K k Ω hp hU h T hT hJ C hC hNH S hΔ hπ hS' hO hFi x s₀ hP hfin x₀ hx₀ hfw s V hA

end PadicSections.G
