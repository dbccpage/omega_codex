import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part13

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace BoundedSpace₂

def Bd : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C₁ T π₁ → Mor k C₂ T π₂ →
  ∀ U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂), Gd p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U →
  ∃ c : ℕ, ∀ S : Sf T C₁ C₂, S.Δ₁ = Δ₁ → S.Δ₂ = Δ₂ → S.π₁ = π₁ → S.π₂ = π₂ → S.IsAdmissible₂ k p → 2 ≤ S.m →
    ∀ (a : T.M) (D : C₁.Dv × C₂.Dv), T.Gen h (k0 K k Ω) a → K2 T π₁ π₂ a D →
      ∃ N : Submodule (k0 K k Ω) (S.X → Ω), S.IsAdmissibleFunctionSubspace h (k0 K k Ω) U 1 N ∧ Module.Finite (k0 K k Ω) N ∧
        Module.finrank (k0 K k Ω) N ≤ Module.finrank Ω (U a D) * (S.m ^ 2 + c) ^ h

theorem sa_of_bd (hB : Bd) : TensorSubspaceSecondProperty := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ h1 h2 Δ₁ Δ₂ π₁ π₂ hM1 hM2 U hG
  obtain ⟨c, hc⟩ := hB p K k Ω hp hU h T hT C₁ C₂ h1 h2 Δ₁ Δ₂ π₁ π₂ hM1 hM2 U hG
  refine ⟨c, fun S e1 e2 e3 e4 hS hm a D ha hK => ?_⟩
  obtain ⟨N, hN, hf, hb⟩ := hc S e1 e2 e3 e4 hS hm a D ha hK
  have hle : S.NN h (k0 K k Ω) U 1 ≤ N := sInf_le hN
  exact (Submodule.finrank_mono hle).trans hb

end BoundedSpace₂

end PadicSections.G.Mv
