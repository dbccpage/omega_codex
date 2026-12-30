import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.IndependentPoints

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def LogDerivSpanMulInvariance.SlN : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ C : Cv K Ω, C.IsCurveModel → ∀ (Δ : CoordinateDerivation₂ C) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C T π →
  ∀ n : ℤ, n ≠ 0 → Sl p Δ T (fun V => n • π V) = Sl p Δ T π

def LogDerivSpanMulInvariance.LogDerivativeSpaceRankBound : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ C : Cv K Ω, C.IsCurveModel → ∀ (Δ : CoordinateDerivation₂ C) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C T π →
    I1 k C T π → NonzeroMultipleCondition C T π → R4 k p Δ T π →
    FiniteDimensional Ω (Sl p Δ T π) ∧ 4 ≤ Module.finrank Ω (Sl p Δ T π)

def LogDerivSpanMulInvariance.HyperplaneRatiosPthPowers : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ C : Cv K Ω, C.IsCurveModel → ∀ (Δ : CoordinateDerivation₂ C) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C T π →
    I1 k C T π → NonzeroMultipleCondition C T π → R4 k p Δ T π →
  ∀ n : ℤ, n ≠ 0 → ∀ z₀ z₁ z₂ : C.CurvePlace₂, C.IsGenericPointOver (k0 K k Ω) z₀ → C.IsGenericPointOver (k0 K k Ω) z₁ →
    C.IsGenericPointOver (k0 K k Ω) z₂ → IndependentMovedPoints.Fr k C z₀ z₁ → IndependentMovedPoints.Fr k C z₀ z₂ →
    IndependentMovedPoints.Fr k C z₁ z₂ →
    Sl p Δ T (fun V => n • π V) = Submodule.span Ω (IndependentMovedPoints.LogDerivativeGenerators k p Δ T (fun V => n • π V)) →
    FiniteDimensional Ω (Sl p Δ T (fun V => n • π V)) →
    4 ≤ Module.finrank Ω (Sl p Δ T (fun V => n • π V)) →
    ∀ a : Fin 3 → Ω, a ≠ 0 → (∀ u ∈ IndependentMovedPoints.LogDerivativeGenerators k p Δ T (fun V => n • π V),
      a 0 * C.vl z₀ u + a 1 * C.vl z₁ u + a 2 * C.vl z₂ u = 0) →
    ∃ H : Submodule Ω C.F, H ≤ Sl p Δ T (fun V => n • π V) ∧
      (H = Sl p Δ T (fun V => n • π V) ∨
        Module.finrank Ω H + 1 = Module.finrank Ω (Sl p Δ T (fun V => n • π V))) ∧
      ∀ u ∈ H, ∀ u' ∈ H, u * Δ.dr u' = u' * Δ.dr u

def LogDerivSpanMulInvariance.Hyp : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ C : Cv K Ω, C.IsCurveModel → ∀ (Δ : CoordinateDerivation₂ C) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C T π →
    I1 k C T π → NonzeroMultipleCondition C T π → R4 k p Δ T π →
  ∀ H : Submodule Ω C.F, H ≤ Sl p Δ T π →
    (H = Sl p Δ T π ∨ Module.finrank Ω H + 1 = Module.finrank Ω (Sl p Δ T π)) →
    (∀ u ∈ H, ∀ u' ∈ H, u * Δ.dr u' = u' * Δ.dr u) → False

theorem independentPoints_of_logDerivSpanMulInvariance (hS : LogDerivSpanMulInvariance.SlN) (hK : LogDerivSpanMulInvariance.LogDerivativeSpaceRankBound) (hT3 : LogDerivSpanMulInvariance.HyperplaneRatiosPthPowers)
    (hH : LogDerivSpanMulInvariance.Hyp) : IndependentMovedPoints.O5 := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C hC Δ π hMo hI hN hR n hn z₀ z₁ z₂ g0 g1 g2 f1 f2 f3
    hSl a ha hrel
  have e := hS p K k Ω hp hU h T hT C hC Δ π hMo n hn
  obtain ⟨hfd, hrk⟩ := hK p K k Ω hp hU h T hT C hC Δ π hMo hI hN hR
  obtain ⟨H, hle, hH1, hH2⟩ := hT3 p K k Ω hp hU h T hT C hC Δ π hMo hI hN hR n hn z₀ z₁ z₂ g0 g1
    g2 f1 f2 f3 hSl (e ▸ hfd) (e ▸ hrk) a ha hrel
  rw [e] at hle hH1
  exact hH p K k Ω hp hU h T hT C hC Δ π hMo hI hN hR H hle hH1 hH2

end PadicSections.G.Mv
