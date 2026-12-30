import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def ReturnMapEqPowerMultiple : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C C' : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → C'.IsCurveModelWithThetaCharacteristic →
  ∀ (T₀ : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 K k Ω) T₀ Φ d η i →
  ∀ (T₀' : ThetaVarietyData K Ω) (Φ' : C'.Frm) (d' : C'.Dv → Ω) (η' : ↥(B.DegreeZeroDivisors Ω C'.F) →+ Additive Ωˣ)
    (i' : T₀'.M ≃+ ↥(B.DegreeZeroDivisors Ω C'.F)), C'.IsJacobianData (k0 K k Ω) T₀' Φ' d' η' i' →
  T₀.IsThetaVariety p k C.g → T₀'.IsThetaVariety p k C'.g →
  ∀ (AJ : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T₀) (AJ' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T₀'),
    (∀ V : C.CurvePlace₂, ∃ y : T₀.M, AJ V = ZarhinThetaJacobians.cl T₀ y ∧ (i y : C.Dv) = C.pnt V - C.pnt C.inf) →
    (∀ V : C'.CurvePlace₂, ∃ y : T₀'.M, AJ' V = ZarhinThetaJacobians.cl T₀' y ∧ (i' y : C'.Dv) = C'.pnt V - C'.pnt C'.inf) →
  ∀ (u₁ : ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀') (v₁ : ZarhinThetaJacobians.ThetaQuotientGroup T₀' →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀) (v₂ : ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀') (e : ℕ),
    u₁ ∈ ZarhinThetaJacobians.Hom k T₀ T₀' → v₁ ∈ ZarhinThetaJacobians.Hom k T₀' T₀ → v₂ ∈ ZarhinThetaJacobians.Hom k T₀ T₀' →
    Mor k C T₀' (u₁ ∘ AJ) → Mor k C' T₀ ((p ^ e • v₁) ∘ AJ') →
    (∀ (a : T₀'.M) (X : T₀.M), v₁ (ZarhinThetaJacobians.cl T₀' a) = ZarhinThetaJacobians.cl T₀ X ↔ HasThetaPullbackDatum C T₀' (u₁ ∘ AJ) a (i X : C.Dv)) →
    (∀ (a : T₀.M) (X' : T₀'.M), v₂ (ZarhinThetaJacobians.cl T₀ a) = ZarhinThetaJacobians.cl T₀' X' ↔
      HasThetaPullbackDatum C' T₀ ((p ^ e • v₁) ∘ AJ') a (i' X' : C'.Dv)) →
    v₂ = p ^ e • u₁

end PadicSections.G.Mv
