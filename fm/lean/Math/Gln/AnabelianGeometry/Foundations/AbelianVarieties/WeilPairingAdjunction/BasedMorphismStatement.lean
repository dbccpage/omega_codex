import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def BasedTranslateIsMorphism : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
    Mor k C T (fun V => π V - π C.inf)

def HomMor0 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h h' : ℕ) (T T' : ThetaVarietyData K Ω), T.IsThetaVariety p k h → T'.IsThetaVariety p k h' → ∀ u ∈ ZarhinThetaJacobians.Hom k T T',
  ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π → ∀ P : C.CurvePlace₂, C.IsGenericPointOver (k0 K k Ω) P →
    (∀ y : T'.M, u (π P) = ZarhinThetaJacobians.cl T' y → T'.fl y ≤ C.ptF (k0 K k Ω) P) → Mor k C T' (u ∘ π)

end PadicSections.G.Mv
