import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def AdE : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C₁ : Cv K Ω, C₁.IsCurveModel →
  ∀ (T₁ : ThetaVarietyData K Ω) (Φ₁ : C₁.Frm) (d₁ : C₁.Dv → Ω) (η₁ : ↥(B.DegreeZeroDivisors Ω C₁.F) →+ Additive Ωˣ)
    (i₁ : T₁.M ≃+ ↥(B.DegreeZeroDivisors Ω C₁.F)), C₁.IsJacobianData (k0 K k Ω) T₁ Φ₁ d₁ η₁ i₁ → T₁.IsThetaVariety p k C₁.g →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ u ∈ ZarhinThetaJacobians.Hom k T₁ T, ∀ AJ₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T₁,
    (∀ V : C₁.CurvePlace₂, ∃ y : T₁.M, AJ₁ V = ZarhinThetaJacobians.cl T₁ y ∧ (i₁ y : C₁.Dv) = C₁.pnt V - C₁.pnt C₁.inf) →
    Mor k C₁ T (u ∘ AJ₁) →
  ∀ (m : ℕ) (B : T.M) (B₁ : T₁.M), ¬ p ∣ m → B ∈ T.TorsionPreimageSubgroup m → HasThetaPullbackDatum C₁ T (u ∘ AJ₁) B (i₁ B₁ : C₁.Dv) →
  ∀ (A₁ : T₁.M) (A : T.M), A₁ ∈ T₁.TorsionPreimageSubgroup m → u (ZarhinThetaJacobians.cl T₁ A₁) = ZarhinThetaJacobians.cl T A →
    T.ee m A B * T₁.ee m A₁ B₁ = 1

end PadicSections.G.Mv
