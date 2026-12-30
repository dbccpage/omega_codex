import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part12

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def CubicThetaFirstClauses : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p → HasFiniteSumFibresAwayFromZero C₁ C₂ T S.π₁ S.π₂ → SumMapGenericallyInjective C₁ C₂ (k0 K k Ω) T S.π₁ S.π₂ →
  ∀ x : S.X, (S.Rx (k0 K k Ω) x).FG ∧ (S.Rx (k0 K k Ω) x : Set Ω) ⊆ S.E (k0 K k Ω) x ∧
    (∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → (S.Up (k0 K k Ω) x s ↔ ∀ r ∈ S.Rx (k0 K k Ω) x, r ∈ s.w))

def CubicThetaFourthClause : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p → HasFiniteSumFibresAwayFromZero C₁ C₂ T S.π₁ S.π₂ → SumMapGenericallyInjective C₁ C₂ (k0 K k Ω) T S.π₁ S.π₂ →
  ∀ x : S.X, ∀ s s₀ : Sp Ω, S.Up (k0 K k Ω) x s₀ → S.SpecializationExtends (k0 K k Ω) x s s₀ →
    T.red s (S.rep x) - T.red s₀ (S.rep x) ∈ T.Λ

def CubicThetaFifthClause : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p → HasFiniteSumFibresAwayFromZero C₁ C₂ T S.π₁ S.π₂ → SumMapGenericallyInjective C₁ C₂ (k0 K k Ω) T S.π₁ S.π₂ →
  ∀ x : S.X, ∃ e : ℕ, ∀ φ ∈ S.E (k0 K k Ω) x, ∃ r ∈ S.Rx (k0 K k Ω) x, ∃ r' ∈ S.Rx (k0 K k Ω) x,
    r' ≠ 0 ∧ φ ^ p ^ e * r' = r

def CubicThetaSixthClause : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p → HasFiniteSumFibresAwayFromZero C₁ C₂ T S.π₁ S.π₂ → SumMapGenericallyInjective C₁ C₂ (k0 K k Ω) T S.π₁ S.π₂ →
  ∀ x : S.X, ∃ t : Finset Ω, S.IntegralElementsAt (k0 K k Ω) x = Submodule.span (S.Rx (k0 K k Ω) x) (t : Set Ω)

theorem t6_of_cubicTheta_clauses (ha : CubicThetaFirstClauses) (hb : CubicThetaFourthClause) (hc : CubicThetaFifthClause) (hd : CubicThetaSixthClause) : T6 := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ S hS hF hO x
  obtain ⟨a1, a2, a3⟩ := ha p K k Ω hp hU h T hT C₁ C₂ S hS hF hO x
  exact ⟨a1, a2, a3, hb p K k Ω hp hU h T hT C₁ C₂ S hS hF hO x,
    hc p K k Ω hp hU h T hT C₁ C₂ S hS hF hO x, hd p K k Ω hp hU h T hT C₁ C₂ S hS hF hO x⟩

end PadicSections.G.Mv
