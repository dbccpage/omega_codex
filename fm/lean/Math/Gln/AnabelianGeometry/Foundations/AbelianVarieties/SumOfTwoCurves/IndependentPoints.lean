import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.GenericOverAlgebraicExtension
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.Main02

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section H

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

variable (k) in
def IndependentMovedPoints.Fr (C : Cv K Ω) (z w : C.CurvePlace₂) : Prop :=
  Algebra.trdeg (k0 K k Ω) (IntermediateField.extendScalars
    ((le_pointField₄ C (k0 K k Ω) z).trans le_sup_left :
      k0 K k Ω ≤ C.ptF (k0 K k Ω) z ⊔ C.ptF (k0 K k Ω) w)) = 2

variable (k) in
def IndependentMovedPoints.LogDerivativeGenerators (p : ℕ) {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) (T : ThetaVarietyData K Ω) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) : Set C.F :=
  {u | ∃ (a : T.M) (E : C.Dv) (f : C.F), HasThetaPullbackDatum C T π a E ∧ f ≠ 0 ∧ f ∈ C.FunctionSubfieldOver (k0 K k Ω) ∧
    B.IsDivOf Ω C.F f (p • E) ∧ u = Δ.dl f}

end H

def IndependentMovedPoints.O2 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ C : Cv K Ω, C.IsCurveModel → ∀ (Δ : CoordinateDerivation₂ C) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C T π →
    I1 k C T π → NonzeroMultipleCondition C T π → R4 k p Δ T π →
  ∀ n : ℤ, n ≠ 0 → ∀ (P₁ V₁ P₂ V₂ : C.CurvePlace₂), G2 C C (k0 K k Ω) P₁ P₂ →
    n • (π P₁ + -π P₂) = n • (π V₁ + -π V₂) → V₁ ≠ P₁ → V₂ ≠ P₂ →
    GenericOverAlgebraicExtension.IsGenericOverClosures C (k0 K k Ω) P₁ V₁ → GenericOverAlgebraicExtension.IsGenericOverClosures C (k0 K k Ω) P₁ V₂ →
    GenericOverAlgebraicExtension.IsGenericOverClosures C (k0 K k Ω) P₂ V₁ → GenericOverAlgebraicExtension.IsGenericOverClosures C (k0 K k Ω) P₂ V₂ →
    C.IsGenericPointOver (k0 K k Ω) V₁ ∧ C.IsGenericPointOver (k0 K k Ω) V₂ ∧ IndependentMovedPoints.Fr k C P₂ V₁ ∧
      IndependentMovedPoints.Fr k C P₂ V₂ ∧ IndependentMovedPoints.Fr k C V₁ V₂

def IndependentMovedPoints.LogDerivativeSpanAndRelation : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ C : Cv K Ω, C.IsCurveModel → ∀ (Δ : CoordinateDerivation₂ C) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C T π →
    I1 k C T π → NonzeroMultipleCondition C T π → R4 k p Δ T π →
  ∀ n : ℤ, n ≠ 0 → ∀ (P₁ V₁ P₂ V₂ : C.CurvePlace₂), G2 C C (k0 K k Ω) P₁ P₂ →
    n • (π P₁ + -π P₂) = n • (π V₁ + -π V₂) → V₁ ≠ P₁ → V₂ ≠ P₂ →
    GenericOverAlgebraicExtension.IsGenericOverClosures C (k0 K k Ω) P₁ V₁ → GenericOverAlgebraicExtension.IsGenericOverClosures C (k0 K k Ω) P₁ V₂ →
    GenericOverAlgebraicExtension.IsGenericOverClosures C (k0 K k Ω) P₂ V₁ → GenericOverAlgebraicExtension.IsGenericOverClosures C (k0 K k Ω) P₂ V₂ →
    Sl p Δ T (fun V => n • π V) = Submodule.span Ω (IndependentMovedPoints.LogDerivativeGenerators k p Δ T (fun V => n • π V)) ∧
    ∃ a : Fin 3 → Ω, a ≠ 0 ∧ ∀ u ∈ IndependentMovedPoints.LogDerivativeGenerators k p Δ T (fun V => n • π V),
      a 0 * C.vl P₂ u + a 1 * C.vl V₁ u + a 2 * C.vl V₂ u = 0

def IndependentMovedPoints.O5 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ C : Cv K Ω, C.IsCurveModel → ∀ (Δ : CoordinateDerivation₂ C) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C T π →
    I1 k C T π → NonzeroMultipleCondition C T π → R4 k p Δ T π →
  ∀ n : ℤ, n ≠ 0 → ∀ z₀ z₁ z₂ : C.CurvePlace₂, C.IsGenericPointOver (k0 K k Ω) z₀ → C.IsGenericPointOver (k0 K k Ω) z₁ →
    C.IsGenericPointOver (k0 K k Ω) z₂ → IndependentMovedPoints.Fr k C z₀ z₁ → IndependentMovedPoints.Fr k C z₀ z₂ →
    IndependentMovedPoints.Fr k C z₁ z₂ →
    Sl p Δ T (fun V => n • π V) = Submodule.span Ω (IndependentMovedPoints.LogDerivativeGenerators k p Δ T (fun V => n • π V)) →
    ∀ a : Fin 3 → Ω, a ≠ 0 → (∀ u ∈ IndependentMovedPoints.LogDerivativeGenerators k p Δ T (fun V => n • π V),
      a 0 * C.vl z₀ u + a 1 * C.vl z₁ u + a 2 * C.vl z₂ u = 0) → False

theorem genericOverAlgebraic_of_independentPoints (h2 : IndependentMovedPoints.O2) (h34 : IndependentMovedPoints.LogDerivativeSpanAndRelation) (h5 : IndependentMovedPoints.O5) :
    GenericOverAlgebraicExtension.Core := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C hC Δ π hMo hI hN hR n hn P₁ V₁ P₂ V₂ hG he h1' h2'
    ga ga' gb gb'
  obtain ⟨hg1, hg2, f1, f2, f3⟩ := h2 p K k Ω hp hU h T hT C hC Δ π hMo hI hN hR n hn P₁ V₁ P₂ V₂
    hG he h1' h2' ga ga' gb gb'
  obtain ⟨hSl, a, ha, hrel⟩ := h34 p K k Ω hp hU h T hT C hC Δ π hMo hI hN hR n hn P₁ V₁ P₂ V₂
    hG he h1' h2' ga ga' gb gb'
  exact h5 p K k Ω hp hU h T hT C hC Δ π hMo hI hN hR n hn P₂ V₁ V₂ hG.1 hg1 hg2 f1 f2 f3 hSl a ha
    hrel

end PadicSections.G.Mv
