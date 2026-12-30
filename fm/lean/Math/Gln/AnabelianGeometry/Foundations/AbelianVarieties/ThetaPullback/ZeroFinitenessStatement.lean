import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def ThetaZeroPlacesFinite : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ b : T.M, (∃ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y ∧ T.ϑ (y + b) ≠ 0) →
    {V : C.CurvePlace₂ | ∃ y : T.M, π V = ZarhinThetaJacobians.cl T y ∧ T.ϑ (y + b) = 0}.Finite

def ThetaRatioIsValue : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ (n : ℕ) (B B' : Fin n → T.M), ∑ i, B i = ∑ i, B' i →
    (∃ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y ∧ T.ThetaTranslateProduct B' y ≠ 0) →
    ∃ φ : C.F, ∀ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y → T.ThetaTranslateProduct B' y ≠ 0 →
      φ ∈ V.1 ∧ C.vl V φ = T.ThetaTranslateProduct B y / T.ThetaTranslateProduct B' y

end PadicSections.G.Mv
