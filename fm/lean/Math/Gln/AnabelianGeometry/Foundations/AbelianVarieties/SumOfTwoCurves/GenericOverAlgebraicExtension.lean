import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.DifferenceCase

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def GenericOverAlgebraicExtension.IsGenericOverClosures {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L0 : IntermediateField K Ω) (P V : C.CurvePlace₂) : Prop :=
  ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L → C.ptF L0 P ≤ L → (∀ a ∈ L, IsAlgebraic (C.ptF L0 P) a) →
    C.IsGenericPointOver L V

def GenericOverAlgebraicExtension.O1 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ C : Cv K Ω, C.IsCurveModel → ∀ (Δ : CoordinateDerivation₂ C) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C T π →
    I1 k C T π → NonzeroMultipleCondition C T π → R4 k p Δ T π →
  ∀ n : ℤ, n ≠ 0 → ∀ (P₁ V₁ P₂ V₂ : C.CurvePlace₂), G2 C C (k0 K k Ω) P₁ P₂ →
    n • (π P₁ + -π P₂) = n • (π V₁ + -π V₂) → V₁ ≠ P₁ → V₂ ≠ P₂ →
    GenericOverAlgebraicExtension.IsGenericOverClosures C (k0 K k Ω) P₁ V₁ ∧ GenericOverAlgebraicExtension.IsGenericOverClosures C (k0 K k Ω) P₁ V₂ ∧
    GenericOverAlgebraicExtension.IsGenericOverClosures C (k0 K k Ω) P₂ V₁ ∧ GenericOverAlgebraicExtension.IsGenericOverClosures C (k0 K k Ω) P₂ V₂

def GenericOverAlgebraicExtension.Core : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ C : Cv K Ω, C.IsCurveModel → ∀ (Δ : CoordinateDerivation₂ C) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C T π →
    I1 k C T π → NonzeroMultipleCondition C T π → R4 k p Δ T π →
  ∀ n : ℤ, n ≠ 0 → ∀ (P₁ V₁ P₂ V₂ : C.CurvePlace₂), G2 C C (k0 K k Ω) P₁ P₂ →
    n • (π P₁ + -π P₂) = n • (π V₁ + -π V₂) → V₁ ≠ P₁ → V₂ ≠ P₂ →
    GenericOverAlgebraicExtension.IsGenericOverClosures C (k0 K k Ω) P₁ V₁ → GenericOverAlgebraicExtension.IsGenericOverClosures C (k0 K k Ω) P₁ V₂ →
    GenericOverAlgebraicExtension.IsGenericOverClosures C (k0 K k Ω) P₂ V₁ → GenericOverAlgebraicExtension.IsGenericOverClosures C (k0 K k Ω) P₂ V₂ → False

theorem differenceCase_of_genericOverAlgebraic (h1 : GenericOverAlgebraicExtension.O1) (h2 : GenericOverAlgebraicExtension.Core) : SumOfTwoCurvesDifferenceCase.Main := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C hC Δ π hMo hI hN hR n hn P₁ V₁ P₂ V₂ hG he h1' h2'
  obtain ⟨a, b, c, d⟩ := h1 p K k Ω hp hU h T hT C hC Δ π hMo hI hN hR n hn P₁ V₁ P₂ V₂ hG he h1' h2'
  exact h2 p K k Ω hp hU h T hT C hC Δ π hMo hI hN hR n hn P₁ V₁ P₂ V₂ hG he h1' h2' a b c d

end PadicSections.G.Mv
