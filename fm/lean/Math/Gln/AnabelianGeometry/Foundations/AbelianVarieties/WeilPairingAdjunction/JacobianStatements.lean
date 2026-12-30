import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def MdJ : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (T : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 K k Ω) T Φ d η i → T.IsThetaVariety p k C.g → C.IsCurveModelWithThetaCharacteristic

def HomMor : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h h' : ℕ) (T T' : ThetaVarietyData K Ω), T.IsThetaVariety p k h → T'.IsThetaVariety p k h' → ∀ u ∈ ZarhinThetaJacobians.Hom k T T',
  ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π → Mor k C T' (u ∘ π)

def ConstantShiftInvariance : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π π' : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π → Mor k C T π' →
  ∀ c : ZarhinThetaJacobians.ThetaQuotientGroup T, (∀ V, π' V = π V + c) → ∀ (a : T.M) (D : C.Dv), HasThetaPullbackDatum C T π a D → HasThetaPullbackDatum C T π' a D

end PadicSections.G.Mv
