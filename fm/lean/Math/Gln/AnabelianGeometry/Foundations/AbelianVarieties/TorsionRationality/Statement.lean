import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def AlgebraicElementsBoundedDegree : Prop :=
  ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (F : IntermediateField K Ω), F.FG →
    ∃ δ : ℕ, ∀ a ∈ F, IsAlgebraic K a → (minpoly K a).natDegree ≤ δ

def ValuationBoundedQuotients : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω →
  (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ (δ : ℕ) (S : Finset Ω), (↑S : Set Ω) ⊆ k0 K k Ω →
    {t : Ω | t ∈ k0 K k Ω ∧ (minpoly K t).natDegree ≤ δ ∧ ∃ y₀ ∈ k0 K k Ω, ∃ y₁ ∈ k0 K k Ω,
      y₀ ≠ 0 ∧ t * y₀ = y₁ ∧ ∀ w : ValuationSubring Ω, (∃ γ ∈ S, w.valuation y₀ ≤ w.valuation γ) ∧
        ∃ γ ∈ S, w.valuation y₁ ≤ w.valuation γ}.Finite

end PadicSections.G.Mv
