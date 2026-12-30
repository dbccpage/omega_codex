import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part13
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.AlgebraicValuesStatement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.BoundedSpace
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.Part01

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace BoundedSubspaceExistence

def Core : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C₁ T π₁ → Mor k C₂ T π₂ →
  ∀ U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂), Gd p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U →
  ∀ n : ℕ, 1 ≤ n → ∃ c : ℕ, ∀ S : Sf T C₁ C₂, S.Δ₁ = Δ₁ → S.Δ₂ = Δ₂ → S.π₁ = π₁ → S.π₂ = π₂ →
    S.IsAdmissible₂ k p → ∀ (a : T.M) (D : C₁.Dv × C₂.Dv), T.Gen h (k0 K k Ω) a → K2 T π₁ π₂ a D →
      ∃ N : Submodule (k0 K k Ω) (S.X → Ω), S.IsAdmissibleFunctionSubspace h (k0 K k Ω) U n N ∧ Module.Finite (k0 K k Ω) N ∧
        Module.finrank (k0 K k Ω) N ≤ Module.finrank Ω (U a D) * (S.m ^ 2 + c) ^ h

theorem ex_of_core (hC : Core) : MinimalSubspaceStatements.AdmissibleSubspaceExists := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ S U hS hG n hn
  obtain ⟨h1, h2, hM1, hM2, -⟩ := id hS
  obtain ⟨c, hc⟩ := hC p K k Ω hp hU h T hT C₁ C₂ h1 h2 S.Δ₁ S.Δ₂ S.π₁ S.π₂ hM1 hM2 U hG n hn
  obtain ⟨a, ha⟩ := hT.o6c (k0 K k Ω) (baseConstantField_closed_of_universal hU)
  obtain ⟨D, hK, -⟩ := (hG.2 a ha).2
  obtain ⟨N, hN, hf, -⟩ := hc S rfl rfl rfl rfl hS a D ha hK
  exact ⟨N, hN, hf⟩

theorem bd_of_core (hC : Core) : BoundedSpace₂.Bd := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ h1 h2 Δ₁ Δ₂ π₁ π₂ hM1 hM2 U hG
  obtain ⟨c, hc⟩ := hC p K k Ω hp hU h T hT C₁ C₂ h1 h2 Δ₁ Δ₂ π₁ π₂ hM1 hM2 U hG 1 le_rfl
  exact ⟨c, fun S e1 e2 e3 e4 hS _ a D ha hK => hc S e1 e2 e3 e4 hS a D ha hK⟩

end BoundedSubspaceExistence

end PadicSections.G.Mv
